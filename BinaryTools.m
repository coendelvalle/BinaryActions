/*This file contains the general-use functions used in computations for the paper "The binary actions of the sporadic groups" 
These functions can be used to determine the binary actions of a given group G, using the methods described in the paper
together with the supplementary pdf.
AUTHORS: Coen del Valle and Nick Gill.
*/


function FilteredSubgroups(G : prefilt:=func<x|true>, postfilt:=func<x|true>, conjgroup:=G, nocenter:=true)
    /*This function takes as input a group G and three optional arguments: a boolean-valued function 'prefilt', 
    a boolean-valued function 'postfilt', a group 'conjgroup', and a boolean 'nocenter'. The function returns 
    the list of all subgroups of G satisfying the conditions defined by prefilt and postfilt, up to conjugacy
    equivalence under conjgroup. If 'nocenter' is left as true, then the function also excludes subgroups intersecting
    the center of conjgroup non-trivially. The function 'prefilt' should test a property P such that if P holds 
    for a group H then it holds for all overgroups of H, and 'postfilt' should test a property Q such that if Q
    holds for a group H then it holds for all subgroups of H. Both functions take a record object as input with
    fields 'subgroup', 'order', and 'length'.*/
    ZG:=Center(conjgroup);
    M0:={<G,#G,#G,#ZG>};
    a:=1;M:={};i:=1;
    repeat
        newM0:={};
        all:=M join M0;
        for S in M0 do
            for x in MaximalSubgroups(S[1]) do
                if prefilt(x) then
                    H := x`subgroup;
                    invH := <H,#H,#DerivedSubgroup(H),#Center(H)>; // we use some invariants in an effort to speed up the conjugacy checking
                    found := false;
                    for y in all do
                        if y[2] eq invH[2] and y[3] eq invH[3] and y[4] eq invH[4] then // only check conjugacy if the invariants match
                            if IsConjugate(conjgroup, y[1], H) then
                                found := true;
                                break;
                            end if;
                        end if;
                    end for;
                    if not found then
                        newM0:= newM0 join {invH};
                        all:= all join {invH};
                        if nocenter eq true then
                            if postfilt(x) and #(ZG meet H) eq 1 then
                                M:= M join {invH};
                            end if;
                        else
                            if postfilt(x) then
                                M:= M join {invH};
                            end if;
                        end if;
                    end if;
                    aa:=[];
                end if;
            end for;
        end for;
        delete M0;
        M0:=newM0;
        newM0:={};
        if #M0 lt a then
            print "over half way there!";
        end if;
        a:=#M0;
        a,#M;
        i:=i+1;
        print "Currently at depth", i;
    until #M0 eq 0;
    return [x[1] : x in M];
    delete M;
end function;

function NearTITest(G,H)
    /*This function takes as input a group G and a core-free subgroup H of G such that
    the base size of the action of G on the cosets of H is 2. The function tests whether
    this action is binary, using Lemma 2.4 from the paper. If it returns "not binary" then 
    the action is not binary, and if it returns "unclear" then either the function will not
    be able to determine the answer, or it simply needs to be run again.*/
    repeat // we do a random search for elements, first ignoring the intersection condition
        repeat el:=Random(H); until el ne Id(H);
        t:=el^Random(G);
    until IsConjugate(G, sub<G|(t^-1)*(el^-1)>, sub<G|el>);
    ts:=[el,t,(t^-1)*(el^-1)];
    _,g2:=IsConjugate(G, sub<G|ts[1]>, sub<G|ts[2]>); //get conjugating elements to find conjugates of H containing the relevant elements
    _,g3:=IsConjugate(G, sub<G|ts[1]>, sub<G|ts[3]>);
    H1:=H; H2:=H1^g2; H3:=H1^g3;
    if Order(H1 meet H2) eq 1 and Order(H1 meet H3) eq 1 then //now we check the intersection condition; if it holds then we satisfy Lemma 2.4.
        return "not binary";
    else;
        return "unclear";
    end if;
end function;

function TestAll(G,M)
    /*This function takes as input a group G and a list M of base size 2 core-free subgroups
    and repeats NearTITest on each subgroup until it returns "not binary". This function
    should only be used when there is strong evidence that M yields no binary actions,
    as otherwise it will not terminate. If the function terminates, it means that no group
    in M yields a binary action.*/
    total:=#M;
    ms:=[i : i in [1..100]];
    nm := ms[1];
    for i in [1..total] do
        x := M[i];
        repeat a:=NearTITest(G,x); until a eq "not binary";
        pct:=((i) * 100) div total;
        if pct ge nm then
            r:=Max({x : x in ms | x le pct});
            print r, "% complete";
            nm := r+1;
        end if;
    end for;
    return "no binary actions";
end function;

function OrbGen(G,H,h)
    /*This function takes as input a group G, a subgroup H of G, and an element h of G,
    and returns the list of orbits of the action of H on the conjugacy class of h in G.*/
    C:= Class(G,h);
    os:=[];
    repeat
        x:=Random(C);
        orb:= Class(H,x);
        Append(~os,orb);
        C:=C diff orb;
    until #C eq 0;
    return os;
end function;

function OrbReps(G,N,t,inN);
    /*This function takes as input a group G, a subgroup N of G, an element t of G, and 
    the integer 'inN' which is the number of elements in the G-conjugacy class of t that
    are also in N. It returns a list containing exactly one representative for each orbit
    of N on t^G, apart from those which are contained in N.*/
    reps:=[];
    n:=#G/#Centraliser(G,t);
    repeat
        x:=t^Random(G);
        if (not x in N) and (not exists{y : y in reps | IsConjugate(N,y,x)}) then
            m:=#N/#Centraliser(N,x);
            n:=n-m;
            Append(~reps,x);
        end if;
    until n-inN eq 0;
    return reps;
end function;

function Fplus1(G,F,g,h,m)
/* This function takes as input a group G, elements g and h of G with fix(g) contained in fix(h), a subgroup F
of some F_i(g,h) as defined in the paper, and an integer m. It returns a subgroup of F_{i+1}(g,h), obtained
from F by adding m randomly chosen conjugates of h as per the construction described in the paper. The function
will not terminate if every c such that g^c is in F normalises N*/
    N:=Normaliser(G,F);
    cs:={};
    repeat
        repeat c:=Random(G);until not c in N and g^c in F;
        cs:=cs join {c};
    until #cs eq m;
    return sub<G|F,{h^c : c in cs}>;
end function;

function Finf(G,F,g,h : m:=2, n:=5, RunUntilG:=true)
/*This function operates similarly to Fplus1, but repeatedly applies it until either the result is
 the whole group G, or until iterating some chosen number n of times.*/
    if not RunUntilG eq true then
        for i in [1..n] do
            F:=Fplus1(G,F,g,h,m);
        end for;
    else;
        repeat F:=Fplus1(G,F,g,h,m); until F eq G;
    end if;
    return F;
end function;

function filter(G,subs)
 /*This function takes as input a group G and a list (or set) 'subs' of subgroups of G, and returns
 a list of representatives for each conjugacy class of subgroups in subs.*/
    ss:=[];
    if #subs eq 0 then
        return [];
    else
        for s in subs do
            if not exists{x : x in ss | IsConjugate(G,s,x)} then Append(~ss,s);end if;
        end for;
        return ss;
    end if;
end function;

function Closure(G,K,Ks,g)
//See Section 3 of the supplementary pdf for details on this function. 
    ZG:=Center(G);
    for x in [x : x in K | #Fix(x) eq #Fix(g)] do
	    _,t:=IsConjugate(G,g,x);
	    if forall{KK : KK in Ks | (KK^t meet K) ne KK^t} then
            return Set(filter(G,{sub<G|K,KK^t>: KK in Ks}));   
        end if;
    end for;
    "already closed";
    return {K};
end function;

function ExtrapElts(G,K,J: p:=2, kmax:=4)
//See Section 3 of the supplementary pdf for details on this function.
    ZG:=Center(G);
    N:=Normaliser(G,K);
    subs := filter(G,{H : x in Classes(N)
    | not x[3] in K and 
      exists{k : k in [2..kmax] |x[1] eq p^k and x[3]^(p^(k-1)) in J}
      and not exists{t : t in H | Order(t) eq p and not t in J}
      and #(ZG meet H) eq 1 where H := sub<G|K,x[3]>});
    return subs;
end function;



