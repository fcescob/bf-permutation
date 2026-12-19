#set document(
  title: "Berge–Fulkerson covers of cycle-permutation graphs",
  author: "Francesco Baccetti",
  keywords: ("perfect matchings", "cubic graphs", "cycle-permutation graphs"),
)
#let ink = rgb("#182432")
#let teal = rgb("#075c62")
#let rust = rgb("#a44421")
#let hair = rgb("#aabfc0")
#let shade = rgb("#f1f6f5")
#set page(
  paper: "a4",
  margin: (x: 26mm, top: 26mm, bottom: 24mm),
  header: context if counter(page).get().first() > 1 {
    set text(size: 9.2pt, fill: teal)
    smallcaps[Francesco Baccetti]
    h(1fr)
    emph[Berge–Fulkerson covers of cycle-permutation graphs]
    v(4pt)
    line(length: 100%, stroke: 0.45pt + hair)
  },
  footer: context align(center, text(size: 10pt, counter(page).display("1"))),
)
#set text(font: "Libertinus Serif", size: 11.9pt, lang: "en", fill: ink)
#set par(justify: true, leading: 0.68em, spacing: 1em)
#set heading(numbering: "1.1")
#show heading: set text(fill: teal)
#show heading.where(level: 1): set text(size: 17pt)
#show heading.where(level: 2): set text(size: 14.5pt)
#show raw: set text(size: 9.2pt)
#show raw.where(block: true): it => block(width: 100%, fill: shade, inset: (x: 10pt, y: 8pt))[
  #set par(leading: 0.44em, justify: false)
  #it
]
#show math.equation.where(block: true): set block(above: 0.9em, below: 0.9em)
#set list(indent: 0.45em, body-indent: 0.6em, spacing: 0.6em)
#set table(stroke: none, inset: (x: 9pt, y: 3.5pt))
#let claim(title, body) = block(
  width: 100%, breakable: false, inset: (left: 12pt, y: 4pt),
  stroke: (left: 1.7pt + teal), above: 1em, below: 1em,
)[#text(weight: "bold", fill: teal)[#title.#h(0.35em)]#body]
#let lead(body) = text(weight: "bold", fill: teal)[#body.#h(0.26em)]
#let cap(body) = block(width: 100%, above: 5pt, below: 9pt)[
  #set text(size: 10.2pt)
  #set par(leading: 0.48em)
  #body
]
#let endproof = box(width: 0.62em, height: 0.62em, stroke: 0.7pt + teal)
#let numbers = (0, 1, 2, 3, 4, 5, 6)
#let tour-figure() = align(center, block(width: 354pt, height: 98pt, breakable: false)[
  #let point(i, j) = (33pt + i * 48pt, 23pt + j * 51pt)
  #let segment(i, j, m, n, s) = place(top + left, line(start: point(i, j), end: point(m, n), stroke: s))
  #let label(x, y, body) = place(top + left, dx: x - 15pt, dy: y, box(width: 30pt, align(center, body)))
  #for (i, j, m, n) in ((0,0,6,0), (6,0,6,1), (6,1,0,1), (0,1,0,0)) {
    segment(i, j, m, n, 1.1pt + teal)
  }
  #for (i, j, m, n) in ((0,0,5,1), (6,0,3,1), (6,1,3,0), (0,1,5,0)) {
    segment(i, j, m, n, 0.85pt + rust)
  }
  #let rows = (($0^alpha$, $8$, $7$, $6^gamma$, $5$, $4^delta$, $3^beta$),
              ($0^delta$, $5$, $7$, $2^beta$, $8$, $1^alpha$, $3^gamma$))
  #for j in (0, 1) {
    for i in numbers {
      let (x, y) = point(i, j)
      let mark = i in (0, 3, 5, 6)
      let radius = if mark { 2.8pt } else { 1.95pt }
      place(top + left, dx: x - radius, dy: y - radius,
        circle(radius: radius, fill: if mark { rust } else { teal }))
      label(x, y + if j == 0 { -20pt } else { 6pt }, rows.at(j).at(i))
    }
  }
  #label(8pt, 17pt, text(fill: teal)[$C$])
  #label(8pt, 68pt, text(fill: teal)[$D$])
  #label(345pt, 17pt, text(fill: teal)[$arrow.r$])
  #label(345pt, 68pt, text(fill: teal)[$arrow.l$])
])

#align(center)[
  #v(5pt)
  #text(size: 24pt, weight: "bold", fill: ink)[Berge–Fulkerson covers of\ cycle-permutation graphs]
  #v(9pt)
  #text(size: 14pt)[Francesco Baccetti]
]
#v(8pt)
#block(inset: (x: 14pt))[
  #set text(size: 10.7pt)
  #lead[Abstract] Join two disjoint cycles of the same length by an arbitrary perfect matching. We prove that six perfect matchings cover every edge exactly twice. For odd length, two of the six can each use a single joining edge, with the two edges at distance one, three, five or seven along a chosen cycle. We reduce extension of a pair to a parity argument on a cyclic word. A computer-assisted lemma on overlapping intervals of at most eleven names then forces a suitable pair. The calculation tests 2,372 order types, independently of the cycle length.
]

= Statement and strategy

Call the cycles $C,D$ the *rows* and the edges joining them *spokes*. Give the two ends of a spoke the same name. The graph is specified by the two cyclic orders of the names. A perfect matching meets every vertex exactly once. A *Berge–Fulkerson cover* is a list of six perfect matchings, with repetitions allowed, in which every edge occurs exactly twice.

The Berge–Fulkerson conjecture asks for such a cover in every bridgeless cubic graph.#footnote[D. R. Fulkerson, #link("https://doi.org/10.1007/BF01584085")[“Blocking and anti-blocking pairs of polyhedra,”] _Mathematical Programming_ *1* (1971), 168–194.] Here the two rows form a spanning pair of cycles, and the spokes may join them in any permutation.

For odd $n$ and a name $a$, let $N_a$ consist of spoke $a$ and the unique matching of each row with its vertex named $a$ deleted. Indeed, what remains of each row is a path on an even number of vertices, and its end edges are forced successively.

#claim[Theorem][
  Every graph formed from two disjoint simple cycles of length $n >= 3$ and a perfect matching of spokes has a Berge–Fulkerson cover. If $n$ is odd, choose either row as $C$ and orient it arbitrarily. Some cover contains $N_a,N_b$ where $b$ is $s$ steps forward from $a$ on $C$, with $s in {1,3,5,7}$ and $s < n$.
]

If $n$ is even, alternate two colours on both rows and use a third on the spokes. Each colour gives a perfect matching; repeat the three matchings. Henceforth $n$ is odd.

We first fix two distinct names and ask when their two matchings extend. Their symmetric difference forms one tour. The remaining graph pairs up the tour vertices by paths, at most four of which have even length. The ends of these even paths give a short word.

Sections 2–5 prove a sufficient test on this word. Section 6 shows why failure of all short tests would be impossible, using a local statement about four consecutive names. Section 7 proves that statement, including the finite calculation. No matching consisting of all the spokes is prescribed.

#pagebreak()
= Corners and contacts

Fix $a != b$. On each row direct the unique odd arc from $a$ to $b$ and continue in that direction, indexing positions from $0$ at $a$ to $n-1$. Write $d$ for the position of $b$ on this row. The two matchings agree on the pairs
$ (1,2), (3,4), dots, (d-2,d-1) $
inside the odd arc (an empty list if $d=1$). Indeed, deleting either endpoint leaves the interior positions paired off in this order. On the other, even arc the matchings take alternate edges, starting from opposite ends. Thus $U = N_a triangle N_b$, their symmetric difference, is one even circuit: the two even arcs and spokes $a,b$. Traverse it in corner order
$ a_C, quad b_C, quad b_D, quad a_D. $

Delete the union of the two matchings and call the remaining graph $R$. Each vertex of $U$ has degree one in $R$; every other vertex has degree two, with one row edge and one spoke. So $R$ consists of paths pairing the vertices of $U$ and detached circuits, which are even by alternation. At a corner the incident edge of $R$ is a row edge; at every other vertex of $U$ it is a spoke.

#lead[Marks] Mark a path of $R$ if its length in edges is even. By alternation this means that one end is a corner and the other is a noncorner, its *contact*. Each unmarked path meeting a corner consumes two corners. Consequently the number of marks is zero, two or four.

#lead[Tracing] From a corner take the row step given by the pairs
$ (0,1), (2,3), dots, (d-1,d). $
If a corner is reached, discard this path. Otherwise take the spoke. If it lands inside an even arc, record a contact and stop; if not, repeat on the new row. These steps follow the unique residual path, so cannot revisit an interior vertex. Give each mark a different letter and read its letter at both ends in tour order, omitting all other vertices. This gives a cyclic word.

#tour-figure()
#cap[*Figure 1.* Let $C=(0,1,2,3,4,5,6,7,8)$, $D=(0,4,6,3,1,8,2,7,5)$ and $(a,b)=(0,3)$. The rectangle is $U$; each diagonal line represents a whole marked path. For example $0_C$ steps to $1_C$ and crosses to $1_D$. The other contacts, from $3_C,3_D,0_D$, are $2_D,6_C,4_C$. Reading the superscripts clockwise from the top left gives $alpha gamma delta beta gamma alpha beta delta$. Ordinary paths are omitted.]

#pagebreak()
= When does a pair extend?

For a nonempty word form its *adjacency multigraph*: the vertices are letters and each pair of cyclically consecutive occurrences gives an undirected edge, including the pair across the cut. This is a connected four-regular multigraph since every letter occurs twice. A doubled four-cycle has two copies of each edge of a simple four-cycle.

#claim[Pair criterion][
  The matchings $N_a,N_b$ extend to a cover if the word satisfies one of the following conditions:
  - it is empty;
  - it has two letters and they alternate;
  - it has four letters and the adjacency multigraph has no loop and is not a doubled four-cycle.
]

For instance Figure 1 has doubled adjacencies $alpha gamma$ and $beta delta$, and four single adjacencies, so it passes. The criterion is sufficient; a failed test need not rule out a cover containing the pair.

#lead[Four colours] Use the four remaining matching labels as colours. Edges in both fixed matchings need nothing further, edges of $U$ need one colour, and edges of $R$ need two distinct colours. At an interior vertex of a path of $R$ the two incident colour pairs must be complementary. At a tour vertex the two tour colours must be distinct and the residual edge takes their complement.

On a path of length $l$ the incident pairs on the first and last edges differ by $l-1$ complementations. They are therefore equal for odd length and complementary for even length.

It follows that the two visits to the ends of an unmarked path must see the *same* unordered pair of distinct tour colours. At a marked path the two pairs must be complementary, so all four colours must occur. These rules also suffice: starting at one end, alternate complementary pairs along each path. The endpoint rule makes the last pair correct. Do the same on every detached even circuit. Each colour now occurs exactly once at each vertex. For the empty word, alternating two colours on the even tour already gives the required tour colouring.

#lead[The binary problem] Identify the two ends of each residual path, keeping its two visits separate as pairs of ports (edge ends). This gives a four-regular diagram on the tour edges; loops and parallel edges are allowed. Call a vertex *ordinary* if its path was unmarked. With $2r$ marks, $r=1$ or $2$, partition the marked vertices into sets $A,B$ of size $r$. Pin one tour edge to zero. Assign values in $bb(F)_2$ to the tour edges, subject to these rules:

- at an ordinary vertex, equality within each visit;
- at a vertex of $A$, equality of all four port values;
- at a vertex of $B$, zero sum of all four port values.

#claim[Binary criterion][If for some such partition the only assignment is zero, the required tour colouring exists.]

We relate this hypothesis to the word next, then prove the binary criterion by counting modulo two.

#pagebreak()
= Determinants of crossing blocks

Join the occurrences of each letter by a chord. For distinct letters $i,j$, let $c_(i j)$ be one if their occurrences alternate and zero otherwise. Thus $c_(i j)=1$ precisely when one, but not both, of the endpoints of $j$ lies strictly between the endpoints of $i$ in the linear order obtained by cutting the tour. This does not depend on the cut.

#lead[Jump variables] The jump at a visit is the sum of its incoming and outgoing bits. Ordinary visits and visits in $A$ have jump zero. At a letter $j in B$ the two jumps are equal, say $u_j$. Given these jumps, the pinned edge determines every edge by walking around the tour; the values close up since each jump occurs twice. At $i in A$ equality between the two visits now says
$ sum_(j in B) c_(i j) u_j = 0. $
Indeed, jumps met twice between visits cancel. These equations are the only remaining restrictions. Thus binary uniqueness for this partition is equivalent to invertibility of the square crossing block $(c_(i j))_(i in A, j in B)$ over $bb(F)_2$.

For two letters this is alternation. For four letters $a,b,c,d$ put
$ x = c_(a b)c_(c d), quad y = c_(a c)c_(b d), quad z = c_(a d)c_(b c). $
The three unordered bipartitions give determinants $x+y,x+z,y+z$. At least one is nonzero exactly when $x,y,z$ are not all equal. This is the predicate `BF.passes` in `BF/Core.lean`: products are Boolean conjunctions, and it tests $(x != y)$ or $(y != z)$. The empty list passes separately.

#lead[Equivalence with the adjacency test] A loop gives a chord crossing no other, hence a zero row or column in every block. In the loopless four-letter case, the degree equations imply equal multiplicities on opposite pairs of edges: sum the degrees on one pair of vertices and subtract the sum on its complement. The three multiplicities sum to four. Connectedness excludes $(4,0,0)$. We can now work directly on the adjacency multigraph, since each edge represents a constant run of tour bits through ordinary visits.

- $(3,1,0)$. Take two nonadjacent letters as $A$. Each has its own constant bit. Each letter of $B$ sees three copies of one bit and one of the other, forcing equality. The pin forces zero everywhere.
- $(2,1,1)$. Choose the ends of a single edge as $A$. Their constants agree by the shared edge. The sole edge within $B$ is forced to that same value by the zero sums. Again the pin gives uniqueness.
- $(2,2,0)$. In this doubled cycle, opposite letters in $A$ can have independent constants, since each letter of $B$ sees each twice. For adjacent letters in $A$, assign a common constant to all edges touching $A$ and a second constant to both edges within $B$. Either way a nonzero solution survives the pin.

These exhaust the possibilities up to permutation, proving equivalence in both directions for every possible word.

#pagebreak()
= The parity proof

We prove the binary criterion, keeping its partition and pin. Replace the rules at each ordinary vertex temporarily by equality along a chosen pairing of its four ports. This means two equalities, one per pair; the pairing need not be the two visits. We first count colourings for *any fixed choice* of these pairings.

#lead[Binary space] Let $L$ be the vector space of binary edge assignments with the pin, the chosen pairings, and a zero sum at every mark, including those in $A$. With $o$ ordinary vertices and $2r$ marks there are $2o+4r$ edges. The $2o+2r$ local equations have a dependency: their sum counts each edge twice. Including the pin gives
$ dim L >= (2o+4r) - (2o+2r-1) - 1 = 2r. $

Order the four ports at each mark once and for all. For its port values define
$ phi(x) = (x_1+x_2, x_1+x_3). $
On the zero-sum subspace this vanishes precisely when all four bits agree. Concatenate the readings at $A$ and at $B$ to obtain linear maps $X,Y: L arrow bb(F)_2^(2r)$, respectively. In particular $ker X$ is the solution space of the binary problem with these temporary pairings.

#lead[An identity] Write $Omega$ for the block diagonal matrix with $r$ blocks $mat(0,1;1,0)$. For any $x,y in L$,
$ X(x)^t Omega X(y) = Y(x)^t Omega Y(y). $
To see this, at a mark substitute $x_4=x_1+x_2+x_3$ and likewise for $y$. Then
$ sum_(i=1)^4 x_i y_i = (x_1+x_2)(y_1+y_3) + (x_1+x_3)(y_1+y_2). $
At an ordinary vertex the corresponding dot product is zero by the pairings. Over all vertices each edge product appears twice, proving the identity.

#lead[Restricting the count] Take two assignments $x,y in L$ as the two bits of a colouring by $V=bb(F)_2^2$. The pin now has colour zero. At a mark the readings give two vectors $p,q in V$. If the first port has colour $w$, the four colours are
$ w, quad w+p, quad w+q, quad w+p+q. $
They are all different exactly when $[p,q] := det(p,q)=1$. The identity above says that the sum of these brackets over $A$ equals the sum over $B$.

Fix a cyclic order on the three nonzero vectors of $V$. At every mark of $A$ allow only an ordered pair of successive vectors in this order, giving three choices. Each has bracket one. At *one* fixed mark of $B$ require bracket one. If $r=2$, the equality of sums forces the other bracket in $B$ to be one too. Thus every colouring in this restricted count satisfies the marked rules.

#pagebreak()
== Transfer and restoration of the ordinary rules

We show that the restricted count for the chosen pairings is odd exactly when $ker X = {0}$. All sums of counts and all matrix computations below are in characteristic two.

#lead[Nonzero kernel] Choose $0 != h in ker X$. Before imposing the test at the chosen mark of $B$, translate a colouring by $h z$, for a constant $z in V$: on edge $e$ add $h(e) z$. This preserves the pin, pairings and all $A$ readings. The translations act freely, giving orbits of size four. At the tested mark the bracket on an orbit has the form
$ [p + s z, q + t z] = [p,q] + s [z,q] + t [p,z] quad (s,t in bb(F)_2). $
There is no quadratic term because $[z,z]=0$. This affine function sums to zero over $V$, so each orbit contributes evenly.

#lead[Zero kernel] Now $X$ is an isomorphism by the dimension bound. Let $S=Y X^(-1)$. The identity of Section 5 gives $S^t Omega S = Omega$. Since $Omega^(-1)=Omega$, this implies invertibility of $S$ and, by inversion, $S Omega S^t = Omega$.

An allowed tuple of $2r$ vectors at $A$ determines a unique colouring before the $B$ test, by applying $X^(-1)$ to each bit. Write $P$ for the matrix of brackets between all pairs of vectors in this tuple. The corresponding bracket matrix at $B$ is $S P S^t$ by bilinearity. Summing $P$ over the $3^r$ tuples gives $Omega$: each diagonal block has the prescribed off-diagonal ones an odd number of times, while across different blocks the choices are independent and each vector slot sums to zero. Hence the output sum is $S Omega S^t = Omega$. The tested entry is one, proving odd parity.

#lead[Restoring the colour rule] At an ordinary vertex write $P_0$ for the pairing within visits, and $P_1,P_2$ for the other pairings. Modulo two the indicator of the true colour rule is the sum of the equality indicators for $P_1,P_2$. Indeed four identical colours count twice and cancel. A colouring satisfying just one of these pairings has the same two distinct colours at both visits, as required.

#lead[Restoring the binary rule] Keep the other pairings fixed. Drop the two binary equations at this vertex, retaining equality of all four bits at $A$. There remain at most
$ 2(o-1)+3r+r+1 = 2o+4r-1 $
equations on $2o+4r$ edge bits, hence evenly many solutions. Their four loose bits sum to zero, since all other vertices have zero sum. Each loose tuple satisfies one or three pairings. The three kernel sizes therefore sum to zero modulo two. A binary kernel of dimension $d$ has size $2^d$, odd exactly for uniqueness.

Expand the true colour rule at all ordinary vertices. For each term the parity just proved is the corresponding kernel-size parity. The last identity replaces each sum over $P_1,P_2$ by $P_0$, successively. Binary uniqueness for the visits thus gives an odd count of genuine colourings. This proves both criteria. #endproof

#pagebreak()
= The obstruction on four consecutive names

A common row adjacency gives the empty word by taking its two names: both odd arcs are single edges. Suppose, towards a contradiction, that every test for a forward step $1,3,5,7$ less than $n$ fails. There is then no common adjacency, so $n>=5$ (on three names all pairs are adjacent). We use the following statement, proved in Section 7.

#claim[Window lemma][Under this failure hypothesis, let $a,x,y,b$ be four consecutive names on $C$. Orient $D$ so that $a arrow x$ has odd length. These four names then occur on $D$ in the order $a,x,y,b$, and the three successive distances are odd and at least three.]

In particular the orientations for overlapping quadruples agree, since $x arrow y$ is odd in both. Use this single orientation on $D$ and denote successor and predecessor by $p,q$. Number $C$ modulo $n$ and take $(a,x,y,b)=(i,i+1,i+2,i+3)$. Put
$ X=q_x, quad A=p_a, quad B=q_b, quad Y=p_y. $
These four names are distinct and outside the quadruple, by the gap bounds. List them as $L$ in forward $C$ order after $b$, and write $<$ for this linear order.

For $a,x$ the two $C$ corners pair off directly. The $D$ corners at $x,a$ have contacts $X,A$ on $C$. Were $A<X$, the tour would read $X A X A$ since it traverses the exterior backwards. Thus $X<A$; the same reasoning for $y,b$ gives $B<Y$.

For $a,b$, the $C$ corners step to $x,y$. On the odd $D$ arc these positions are odd and even respectively, so their mates are $q_x,p_y$. The resulting contacts are $X,Y$ on $C$; the $D$ corners at $b,a$ have contacts $B,A$ there too. Naming each mark by its contact, the word is $X thin L^"rev" thin Y B A$. The two inequalities leave six shuffles:

#align(center, table(
  columns: 3, align: center,
  table.hline(stroke: 0.65pt + teal),
  [$L$], [Word], [Opposite multiplicities],
  table.hline(stroke: 0.4pt + hair),
  [$X A B Y$], [$X Y B A X Y B A$], [$(2,2,0)$],
  [$X B A Y$], [$X Y A B X Y B A$], [$(2,1,1)$],
  [$X B Y A$], [$X A Y B X Y B A$], [$(2,1,1)$],
  [$B X A Y$], [$X Y A X B Y B A$], [$(2,1,1)$],
  [$B X Y A$], [$X A Y X B Y B A$], [$(2,1,1)$],
  [$B Y X A$], [$X A X Y B Y B A$], [$(3,1,0)$],
  table.hline(stroke: 0.65pt + teal),
))

None has a loop. Only the first fails, so $A<B<Y$. Let $t_i$ be the forward distance from $i$ to $p_i$ on $C$. Unwrap $C$ starting at $i$: the offsets of $A,Y$ are $t_i,2+t_(i+2)$, with no wrap since both lie strictly after $b$ and before $i$. There are at least two steps from $A$ to $Y$, giving $t_(i+2) >= t_i$.

Addition by two cycles through all residues since $n$ is odd. Hence $t_i=t$ is constant and $Y$ is exactly two places after $A$. Thus $B$ immediately follows $A$, giving
$ i+3-t equiv q_(i+3) equiv p_i+1 equiv i+t+1 space (mod n). $
It follows that $t=1$, a common adjacency. This contradiction proves the theorem subject to the lemma. #endproof

#pagebreak()
= The window calculation

We retain the failure hypothesis of Section 6. The aim is to constrain the order on $D$ seen by a short interval on $C$. The main issue is consistency: all tests in that interval have to use the *same* order on the rest of $C$.

== Types and representatives

Take $k$ consecutive names in forward $C$ order and relabel them $0,1,dots,k-1$. On $D$ start at 0 and use the direction in which $0 arrow 1$ has odd length. Record the order $w$ of the window names and the type of the gap following each of them, including the last gap back to 0. For a length $l$ in edges set
$ g(l) = cases(1 &"if " l=1 ",", 2 &"if " l " is positive and even,", 3 &"if " l " is odd and at least three.") $
Write the state as $(w; G)$, with $G$ the list of gap types. These types retain both parity and unit length, so concatenation satisfies $g(l+m)=g(g(l)+g(m))$ for positive lengths. Their sum is a lower bound for $n$ of the same parity as $n$. The unique initial state at $k=2$ is $(01;32)$: the forward gap is odd but not a unit, and the other is positive even. In particular $n>=5$.

For a test $0<=a<b<k$ with $b-a in {1,3,5,7}$, the odd $C$ arc lies entirely inside the window. Every name outside the window is on its even arc. The types determine which $D$ arc between $a,b$ is odd and the parity of the position of each recorded name along it. Thus they determine the direction of every odd-arc row step on $D$ from a recorded name. A unit gap determines the next name exactly. A step into a nonunit gap lands on its nearest interior name and immediately exits by its spoke to the even $C$ arc. Conversely a contact on the even $D$ arc can only have come from the window and has known order there.

#lead[Representative] Use actual $D$ gap lengths $1,4,3$ for types $1,2,3$, giving the new interior names fresh labels $k,k+1,dots$ in $D$ order. Temporarily place these labels in increasing order after the window on $C$. Changing a nonunit length by two preserves the parities and the two possible entry directions. Only the nearest name at each end of such a gap can be used.

There is one possible identification to address. An actual gap of length two has just one interior name, represented here by two distinct end labels. No single test can use both: on the odd $D$ arc that interior position has only one mate, and on the even arc it cannot be entered from a window name by a row step. Split the name into two consecutive labels in the exterior $C$ order, in either order, once for all tests. Occurrences at the same end of a gap always keep the same label. Unused labels can be inserted arbitrarily. Thus *one* total exterior order on the representative reproduces every actual word, including when the window fills the row and there are no exterior labels.

#pagebreak()
== Propagating the comparisons

Here are the trace and order calculations in detail. Let $N$ be the representative length, not necessarily $n$. On each row use position zero at $a$ and the odd direction to $b$. Write $d_r$ for the odd length and use $"name"(r,i)$ and $"pos"(r,v)$ as inverse tables in these coordinates. Give the corners $a_C,b_C,b_D,a_D$ the respective keys $0,N,2N,3N$. The integer gaps between keys do not count tour edges; the keys only sort the visits.

```
Ends(a,b):
    E = empty list
    for (j,r,i) in [(0,C,0), (1,C,d_C), (2,D,d_D), (3,D,0)]:
        repeat:
            i = i+1 if i is even, else i-1
            if i = 0 or i = d_r: break
            v = name(r,i);  r = other row;  i = pos(r,v)
            if i > d_r:
                h = N-i if r = C, else 2*N+i-d_D
                append (j*N,j) and (h,j) to E
                break
    return E sorted by key
```

Indeed, the tour runs backwards on $C$ from $a$ to $b$, then forward on $D$ from $b$ to $a$ in its odd-arc coordinates. The exterior contacts form a single interval in the sorted list, with keys $a < h <= a+N-k$. The label of such a contact is $(a-h) mod N$. The interval is read in *reverse* exterior order. The prefix before this interval and the suffix after it are independent of that order.

For a test, permute just its exterior contacts, at most four, in prospective forward $C$ order. Insert their letters in reverse permutation order between the fixed prefix and suffix. For every failing word retain the set of all strict label comparisons in the permutation, one per ordered pair of earlier and later positions. Call the family of such sets $F_(a b)$. With no exterior contacts the sole permutation is empty; it contributes the empty set exactly on failure.

```
Local(state):
    form F[a,b] for all tests in the window
    R = empty relation on exterior labels
    repeat:
        T = copy of R
        for each family F[a,b]:
            P = {Q in F[a,b] : Q contains no reverse of a pair in R}
            if P is empty: reject
            T = T union (intersection of all Q in P)
        R' = transitive closure of T
        if R' contains a cycle: reject
        if R' = R: accept
        R = R'
```

Every comparison added is necessary: if $R$ holds in a common failing order, that order induces one of the options in each $P$, and respects their common consequences and transitivity. Rejection is therefore sound. Termination follows from monotone growth on a finite set. Acceptance need not certify that a common order exists.

#pagebreak()
== Growing and sliding windows

Let $S_k$ be the retained set of length-$k$ types. Given $S_(k-1)$, generate candidates as follows. In each old type insert the new name $k-1$ into one gap of type $t$, replacing the gap by two with types $u,v in {1,2,3}$ in that order. Require $g(u+v)=t$. Disallow a new unit gap between $k-2$ and $k-1$ in either direction, since these names are adjacent on $C$. The old type is the *prefix*: removing the new name merges the split gaps and recovers it uniquely. Orientation does not change, since the first two names are retained.

To compute the *suffix* of a candidate, remove name 0, merge its incident gaps using $g$, subtract one from each remaining name, and rotate to start at the new 0. If the forward distance to the new 1 is even, reverse the direction. In this operation $(0,w_1,dots,w_m)$ becomes $(0,w_m,dots,w_1)$ and the full list of following gaps is reversed. The result is normalized exactly as a window starting one place later on $C$.

Require the suffix also to be in $S_(k-1)$. Each candidate accepted by the comparison test now gives a directed arrow from its prefix to its suffix, labelled by the candidate itself. Keep parallel arrows distinct. Delete arrows with no incoming arrow at their tail or no outgoing arrow at their head, repeating until stable.

```
S[2] = {(01;32)}
for k = 3,...,11:
    arrows = empty set; tested = 0
    for L in S[k-1]:
        for W in all admissible gap splits of L:
            H = normalized suffix of W
            if H not in S[k-1]: continue
            tested = tested + 1
            if Local(W) accepts: add (L,W,H) to arrows
    local = size(arrows)
    repeat:
        live = set of tails intersected with set of heads of arrows
        new = {(L,W,H) in arrows : L in live and H in live}
        if new = arrows: break
        arrows = new
    S[k] = {W : (L,W,H) in arrows}
    minimum = min(sum of gap types of W for W in S[k])
```

#lead[Why sliding is safe] Suppose $n>=k$ and all actual windows of length $k-1$ are retained. Each actual length-$k$ window is an admissible split with retained suffix, and its actual common failing order ensures that it passes the local filter. Sliding once around $C$ gives a closed walk of these arrows: the suffix of one window is the prefix of the next. No first deletion of a walk arrow is possible, since both its neighbours on the walk are present. Thus every actual length-$k$ window belongs to $S_k$. The numerical lower bounds on the next page justify $n>=k$ at every application.

#pagebreak()
== The finite calculation and its conclusion

The recurrence gives the following counts. “Tested” counts candidates after the suffix check, “Local” those remaining after comparisons, and “Sliding” those left after the arrow deletions. The minimum refers to the sum of gap types after sliding.

#align(center, table(
  columns: 5, align: right, inset: (x: 13pt, y: 4pt),
  table.hline(stroke: 0.75pt + teal),
  table.header([$k$], [Tested], [Local], [Sliding], [Minimum]),
  table.hline(stroke: 0.4pt + hair),
  [3], [6], [5], [5], [7],
  [4], [43], [16], [16], [9],
  [5], [83], [73], [73], [9],
  [6], [495], [144], [134], [11],
  [7], [382], [315], [300], [13],
  [8], [1,025], [311], [56], [15],
  [9], [96], [74], [29], [19],
  [10], [96], [58], [42], [21],
  [11], [146], [135], [121], [25],
  table.hline(stroke: 0.75pt + teal),
))

#lead[Length and restriction] The initial state gives $n>=5$. After each step the minimum is at least $k+1$, so by induction the failure hypothesis permits the next window. This avoids any assumption that the rows are long. Finally, in *every* one of the 121 states of $S_11$, deleting all but names $0,1,2,3$ and merging their intervening gaps gives
$ (0 thin 1 thin 2 thin 3 ; 3 thin 3 thin 3 thin 2). $
The orientation is unchanged. This says precisely that the first four names occur in their $C$ order with all three successive distances odd and at least three. As every quadruple starts a window, the window lemma follows. Together with Section 6 and the pair criterion this proves the theorem. #endproof

#lead[Replay] From the project root run `python3 -B checker/check_windows.py`. The standalone script uses only the Python standard library. It generates the states from the initial pair, prints the counts and minima, checks the length bounds and computes the restriction separately for each final state. The table is not an input. In total 2,372 candidates are tested, rather than graphs up to any bound on $n$.

#lead[Finding a pair] Once the cyclic orders and their inverses are indexed, each short test takes bounded time: row steps alternate between rows, no path revisits a vertex, and the odd $C$ arc has at most seven edges. Trying the four permitted distances at each name therefore finds a passing pair in linear time. The parity argument establishes existence of an extension; the time bound concerns only finding the pair.

For example, take $C$ numerical modulo 51 and form $D$ by concatenating $(6i,6i+13,6i+35)$ modulo 51 for $0<=i<17$. Translation by six preserves both cycles and has three orbits, represented by $0,1,2$. Labelling the corners $0,1,2,3$ in tour order, step one gives `3223` at all three starts. Step three gives `02131203`, `02031213`, `01230123`, respectively. All fail; step five at 0 gives `03201213`, which passes. Thus steps one and three alone do not suffice for this test. This does not exclude other covers using those steps.

#pagebreak()
= The formal proof

The accompanying Lean proof uses the same two steps: extend a pair that passes the test, and show that such a pair exists. It does not import the numerical table or run the Python checker.

#lead[Statement] Number the positions on both rows modulo $n$. An arbitrary permutation $e$ joins position $i$ of $C$ to position $e(i)$ of $D$. A rim edge has a row and a starting position; a spoke has its name $i$. The theorem `BF.bergeFulkerson` produces six sets of these edges. In `BF.DoubleCover`, every vertex is incident to a unique member of each set, and for each edge there are two distinct indices such that precisely those two sets contain it. For odd $n$, `BF.oddCover` also gives `BF.ShortPair` for the *same* six sets.

#lead[Extension] Instead of storing a bit on every tour edge, cut the tour just after the pinned edge. Use a jump $u_i$ at both ends of each chord $i$, now including ordinary chords. The incoming bit at a visit is the sum of all earlier jumps. Write $(T u)_i$ for the difference between the two incoming bits at $i$. The three pairings at an ordinary chord are the three binary equations
$ u_i = 0, quad (T u)_i = 0, quad (T u)_i = u_i. $
The first is the visit pairing. Summing the change of a product of two edge bits around the tour gives
$ sum_i (u_i (T v)_i + v_i (T u)_i) = 0. $
Indeed the terms $u_i v_i$ occur twice. This is the conservation identity of Section 5 in jump coordinates. The parity proof in `BF.extension` can use the two bit columns of a local two-by-two matrix in place of its two rows: transposition preserves its determinant. `BF.tourLemma` applies the result to the ordered visits. `BF.completePair` lifts the colours through the residual paths, restores both single-spoke matchings and undoes the changes of coordinates.

#lead[Windows] Lean keeps both directions on $D$. For every ordered pair of distinct window names it stores whether the forward distance is odd, together with the two possibilities for adjacency. Three names $x,y,z$ occur in this cyclic order exactly when
$ d(x,y) + d(y,z) equiv d(x,z) mod 2, $
where $d$ is forward distance on $D$: the two sides before reduction differ by zero or the odd number $n$. Thus the pair data recover all comparisons used by a trace. Two overlapping windows leave only the pair of extreme names undecided. The computation tries its four possible types and checks consistency. A missing successor among the recorded names proves there is room for the next window.

The final check includes the inequalities $A < B < Y$ of Section 6. `BF.windowCalculation` evaluates this finite implication by `native_decide`, so this step trusts Lean’s compiler as well as its kernel. The soundness proof relates the calculation to windows of arbitrary odd length. `BF.shortTrial` concludes that some test passes; `BF.realize` converts it to a trace on the given rows.
