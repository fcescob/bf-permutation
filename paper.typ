#set document(
  title: "Berge–Fulkerson covers of cycle-permutation graphs",
  author: "Francesco Baccetti",
  keywords: ("perfect matchings", "cubic graphs", "cycle-permutation graphs"),
  date: none,
)

#let ink = rgb("#172a3d")
#let teal = rgb("#006761")
#let copper = rgb("#a74924")
#let slate = rgb("#465e6b")
#let hair = rgb("#b2c5c6")
#let wash = rgb("#edf5f3")
#let marks = (teal, copper, rgb("#3c5aab"), rgb("#8f386e"))
#let caps(body) = text(tracking: 0.065em, smallcaps(body))
#set text(font: "Libertinus Serif", size: 11.6pt, lang: "en", fill: ink)
#set par(justify: true, leading: 0.67em, spacing: 1.01em)
#set page(
  paper: "a4",
  margin: (x: 30mm, top: 28mm, bottom: 23mm),
  header-ascent: 21pt,
  header: context if here().page() > 1 {
    set text(size: 9.2pt, fill: teal)
    let folio = text(size: 12pt, fill: ink, counter(page).display("1"))
    if calc.even(here().page()) {
      folio
      h(1fr)
      caps[Francesco Baccetti]
    } else {
      caps[Berge–Fulkerson covers of cycle-permutation graphs]
      h(1fr)
      folio
    }
    v(6pt)
    line(length: 100%, stroke: 0.5pt + hair)
  },
)
#set heading(numbering: "1.1")
#show heading: it => context {
  set text(size: if it.level == 1 { 21pt } else { 17.5pt }, weight: "semibold")
  block(width: 100%, inset: (left: -38pt), above: 17pt, below: 16pt, sticky: true,
    grid(columns: (27pt, 1fr), column-gutter: 11pt, align: (right, left),
      text(fill: copper, weight: "regular", counter(heading).display(it.numbering)),
      it.body,
    ),
  )
}
#show math.equation: set text(size: 0.96em)
#show math.equation.where(block: true): set block(above: 1.15em, below: 1.15em)
#show raw: set text(size: 0.8em, fill: teal)
#show link: set text(fill: teal)
#show footnote.entry: set text(size: 9.5pt, fill: slate)
#set footnote.entry(indent: 0pt, separator: line(length: 48pt, stroke: 0.6pt + hair))
#set list(marker: text(fill: copper)[–], indent: 0.4em, body-indent: 0.57em, spacing: 0.52em)
#set table(stroke: none, inset: (x: 14pt, y: 4.8pt))
#show table: set text(size: 10.9pt, number-width: "tabular")
#show table.cell.where(y: 0): set text(weight: "semibold", fill: teal)
#let lead(body) = text(weight: "semibold", fill: teal)[#body.#h(0.27em)]
#let claim(title, body) = block(
  width: 100%, breakable: false, inset: (x: 12pt, y: 10pt),
  stroke: (top: 0.75pt + teal, bottom: 0.45pt + hair), above: 14pt, below: 14pt,
)[#text(weight: "semibold", fill: teal)[#caps(title).#h(0.36em)]#body]
#let endproof = box(width: 0.57em, height: 0.57em, stroke: 0.75pt + teal)
#let cap(number, body) = block(width: 100%, above: 13pt, below: 16pt)[
  #set text(size: 10.5pt, fill: slate)
  #set par(leading: 0.57em)
  #text(fill: copper, weight: "semibold")[#caps[Figure #number].#h(0.28em)]#body
]

// All diagrams are drawn in the document's own type and colours.
#let shift(p, x, y) = (p.first() + x, p.last() + y)
#let radial(p, r, i, n) = shift(p, r * calc.sin(360deg * i / n), -r * calc.cos(360deg * i / n))
#let segment(p, q, pen, bridge: false) = {
  if bridge { place(top + left, line(start: p, end: q, stroke: 3.8pt + white)) }
  place(top + left, line(start: p, end: q, stroke: pen))
}
#let dot(p, r, fill, pen: none) = place(top + left, dx: p.first() - r, dy: p.last() - r,
  circle(radius: r, fill: fill, stroke: pen))
#let label-at(p, body) = context {
  let size = measure(box(body))
  place(top + left, dx: p.first() - size.width / 2, dy: p.last() - size.height / 2, box(body))
}

// The inner row is the star polygon {17/6}. Leave a small bridge at
// alternating crossings, so that one can follow the cycle through the star.
#let frontispiece = block(width: 246pt, height: 246pt, spacing: 0pt)[
  #let point(i, r) = radial((123pt, 123pt), r, i, 17)
  #let rim(i) = point(i, 118pt)
  #let star(i) = point(i, 77pt)
  #for i in range(17) {
    segment(rim(i), rim(i + 1), 1.65pt + ink)
    segment(rim(i), star(i), 1.25pt + copper)
    segment(star(i), star(i + 6), 1.35pt + teal)
  }
  #for i in range(17) {
    let a = star(i)
    let b = star(i + 6)
    let along(t) = shift(a, t * (b.first() - a.first()), t * (b.last() - a.last()))
    for j in (-4, -2, 1, 3, 5) {
      let t = (1 + calc.tan(j * 180deg / 17) / calc.tan(6 * 180deg / 17)) / 2
      segment(along(t - 0.019), along(t + 0.019), 1.35pt + teal, bridge: true)
    }
    dot(rim(i), 3.9pt, ink, pen: 0.85pt + white)
    dot(star(i), 3.3pt, teal, pen: 0.8pt + white)
  }
]

#align(center)[
  #set par(leading: 0.46em)
  #text(size: 33pt, weight: "semibold")[Berge–Fulkerson covers of\ cycle-permutation graphs]
  #v(5pt)
  #text(size: 15pt, fill: teal, caps[Francesco Baccetti])
  #v(1fr)
  #frontispiece
  #v(12pt)
  #text(size: 10.5pt, fill: slate)[_Two cycles of steps 1 and 6 modulo 17, joined at equal names._]
]
#v(1fr)
#block(inset: (x: 12pt))[
  #set par(leading: 0.73em)
  #lead[Abstract] Join two disjoint cycles of the same length by an arbitrary perfect matching. We prove that six perfect matchings cover every edge exactly twice. For odd length, two of the six can each use a single joining edge, with the two edges at distance one, three, five or seven along a chosen cycle. We reduce extension of a pair to a parity argument on a cyclic word. A computer-assisted lemma on overlapping intervals of at most eleven names then forces a suitable pair. The calculation tests 2,372 order types, independently of the cycle length.
]
#v(1fr)
#block(width: 100%, stroke: (top: 0.5pt + hair), inset: (top: 13pt))[
  #set text(size: 10.5pt)
  #context {
    let sections = query(heading.where(level: 1))
    let entry(it) = {
      let loc = it.location()
      link(loc)[#text(fill: ink, it.body)#h(1fr)#counter(page).at(loc).first()]
    }
    grid(columns: (0.95fr, 1.05fr), column-gutter: 30pt, row-gutter: 7pt,
      ..range(4).map(i => (entry(sections.at(i)), entry(sections.at(i + 4)))).flatten())
  }
]

#pagebreak()
= Statement and strategy

Call the cycles $C,D$ the *rows* and the edges joining them *spokes*. Give the two ends of a spoke the same name. The graph is specified by the two cyclic orders of the names. A perfect matching meets every vertex exactly once. A *Berge–Fulkerson cover* is a list of six perfect matchings, with repetitions allowed, in which every edge occurs exactly twice.

The Berge–Fulkerson conjecture asks for such a cover in every bridgeless cubic graph.#footnote[#h(0.3em)D. R. Fulkerson, #link("https://doi.org/10.1007/BF01584085")[“Blocking and anti-blocking pairs of polyhedra,”] _Math. Programming_ *1* (1971), 168–194.] Here the two rows form a spanning pair of cycles, and the spokes may join them in any permutation.

For odd $n$ and a name $a$, let $N_a$ consist of spoke $a$ and the unique matching of each row with its vertex named $a$ deleted. Indeed, what remains of each row is a path on an even number of vertices, and its end edges are forced successively.

#let rows = (range(9), (0, 4, 6, 3, 1, 8, 2, 7, 5))
#let matching(a) = block(width: 196pt, height: 115pt, spacing: 0pt)[
  #let pos(j, i) = (23pt + i * 20pt, 26pt + j * 49pt)
  #for (j, row) in rows.enumerate() {
    let k = row.position(v => v == a)
    label-at((5pt, pos(j, 0).last()), if j == 0 { $C$ } else { $D$ })
    for i in range(9) {
      let pen = if calc.odd(calc.rem(i + 9 - k, 9)) { 2.4pt + teal } else { 0.75pt + hair }
      if i < 8 {
        segment(pos(j, i), pos(j, i + 1), pen)
      } else {
        let lift = if j == 0 { -28pt } else { 28pt }
        place(top + left, curve(curve.move(pos(j, 8)), curve.cubic(
          shift(pos(j, 8), 0pt, lift), shift(pos(j, 0), 0pt, lift), pos(j, 0)), stroke: pen))
      }
    }
  }
  #for i in range(9) {
    segment(pos(0, i), pos(1, rows.last().position(v => v == i)), 0.55pt + hair)
  }
  #segment(pos(0, a), pos(1, rows.last().position(v => v == a)), 2.4pt + copper, bridge: true)
  #for (j, row) in rows.enumerate() {
    for (i, v) in row.enumerate() {
      dot(pos(j, i), 6.3pt, white, pen: 0.8pt + if v == a { copper } else { teal })
      label-at(pos(j, i), text(size: 10pt, str(v)))
    }
  }
  #label-at((103pt, 110pt), $N_#a$)
]
#v(9pt)
#grid(columns: (1fr, 1fr), align: center, matching(0), matching(3))
#cap(1)[Two single-spoke matchings on the same pair of rows. The heavy row edges pair off the remaining vertices, beginning just after the chosen spoke.]

#claim[Theorem][
  #set text(size: 12.4pt)
  Every graph formed from two disjoint simple cycles of length #box[$n >= 3$] and a perfect matching of spokes has a Berge–Fulkerson cover.

  If $n$ is odd, choose either row as $C$ and orient it arbitrarily. Some cover contains $N_a,N_b$ where $b$ is $s$ steps forward from $a$ on $C$, with $s in {1,3,5,7}$ and $s < n$.
]

If $n$ is even, alternate two colours on both rows and use a third on the spokes. Each colour gives a perfect matching; repeat the three matchings. Henceforth $n$ is odd.

#lead[Strategy] Fix two distinct names and ask when their matchings extend. Their symmetric difference forms one tour. The remaining graph pairs up the tour vertices by paths, at most four of which have even length. The ends of these even paths give a short word.

Sections 2–5 prove a sufficient test on this word. Section 6 shows why failure of all short tests would be impossible, using a local statement about four consecutive names. Section 7 proves that statement, including the finite calculation. Section 8 explains the formal proof in Lean. No matching consisting of all the spokes is prescribed.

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

#let tour = block(width: 386pt, height: 154pt, spacing: 0pt)[
  #let pos(i, j) = (31pt + i * 54pt, 26pt + j * 102pt)
  #let names = ((0, 8, 7, 6, 5, 4, 3), (0, 5, 7, 2, 8, 1, 3))
  #let letters = ($alpha$, $beta$, $gamma$, $delta$)
  #let paths = (((0, 0), (5, 1)), ((6, 0), (3, 1)), ((6, 1), (3, 0)), ((0, 1), (5, 0)))
  #for (p, q) in (((0, 0), (6, 0)), ((6, 0), (6, 1)), ((6, 1), (0, 1)), ((0, 1), (0, 0))) {
    segment(pos(..p), pos(..q), 1.35pt + ink)
  }
  #for (j, row) in names.enumerate() {
    label-at((7pt, pos(0, j).last()), if j == 0 { $C$ } else { $D$ })
    label-at((378pt, pos(0, j).last()), if j == 0 { $arrow.r$ } else { $arrow.l$ })
    for (i, name) in row.enumerate() {
      dot(pos(i, j), 2.55pt, ink)
      label-at(shift(pos(i, j), 0pt, if j == 0 { -15pt } else { 15pt }), str(name))
    }
  }
  #for (i, ends) in paths.enumerate() {
    let color = marks.at(i)
    segment(pos(..ends.first()), pos(..ends.last()), 1.65pt + color, bridge: true)
    for (k, end) in ends.enumerate() {
      let p = pos(..end)
      dot(p, 4pt, if k == 0 { white } else { color }, pen: 1.5pt + color)
      label-at(shift(p, 8pt, if end.last() == 0 { -20pt } else { 10pt }),
        text(size: 10pt, fill: color, letters.at(i)))
    }
  }
]
#v(20pt)
#align(center, tour)
#v(6pt)
#grid(columns: (1fr,) * 4, align: center,
  text(fill: marks.at(0))[$alpha: 0_C arrow 1_C arrow 1_D$],
  text(fill: marks.at(1))[$beta: 3_C arrow 2_C arrow 2_D$],
  text(fill: marks.at(2))[$gamma: 3_D arrow 6_D arrow 6_C$],
  text(fill: marks.at(3))[$delta: 0_D arrow 4_D arrow 4_C$],
)
#cap(2)[The tour $U$ for $C=(0,1,2,3,4,5,6,7,8)$, $D=(0,4,6,3,1,8,2,7,5)$ and $(a,b)=(0,3)$. Each diagonal traces a marked path from a corner (open) to its contact (filled). Ordinary paths are omitted. Clockwise from the top left the superscripts read $alpha gamma delta beta gamma alpha beta delta$.]

#pagebreak()
= When does a pair extend?

For a nonempty word form its *adjacency multigraph*: the vertices are letters and each pair of cyclically consecutive occurrences gives an undirected edge, including the pair across the cut. This is a connected four-regular multigraph since every letter occurs twice. A doubled four-cycle has two copies of each edge of a simple four-cycle.

#claim[Pair criterion][
  The matchings $N_a,N_b$ extend to a cover in any of these cases:

  - the word is empty;
  - it has two letters and they alternate;
  - it has four letters and its multigraph is loopless but not a doubled four-cycle.
]

For instance Figure 2 has doubled adjacencies $alpha gamma$ and $beta delta$, and four single adjacencies, so it passes. The criterion is sufficient; a failed test need not rule out a cover containing the pair.

#lead[Four colours] Use the four remaining matching labels as colours. Edges in both fixed matchings need nothing further, edges of $U$ need one colour, and edges of $R$ need two distinct colours. At an interior vertex of a path of $R$ the two incident colour pairs must be complementary. At a tour vertex the two tour colours must be distinct and the residual edge takes their complement.

On a path of length $l$ the incident pairs on the first and last edges differ by $l-1$ complementations. They are therefore equal for odd length and complementary for even length.

It follows that the two visits to the ends of an unmarked path must see the *same* unordered pair of distinct tour colours. At a marked path the two pairs must be complementary, so all four colours must occur. These rules also suffice: starting at one end, alternate complementary pairs along each path. The endpoint rule makes the last pair correct. Do the same on every detached even circuit. Each colour now occurs exactly once at each vertex. For the empty word, alternating two colours on the even tour already gives the required tour~colouring.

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
The three unordered bipartitions give determinants $x+y,x+z,y+z$. At least one is nonzero exactly when $x,y,z$ are not all equal. This is the predicate `BF.passes` in #box[`BF/Core.lean`]: products are Boolean conjunctions, and it tests $(x != y)$ or $(y != z)$. The empty list passes~separately.

#lead[Equivalence with the adjacency test] A loop gives a chord crossing no other, hence a zero row or column in every block. In the loopless four-letter case, the degree equations imply equal multiplicities on opposite pairs of edges: sum the degrees on one pair of vertices and subtract the sum on its complement. The three multiplicities sum to four. Connectedness excludes $(4,0,0)$. We can now work directly on the adjacency multigraph, since each edge represents a constant run of tour bits through ordinary visits.

#let multiplicity(m, body) = {
  let sketch = block(width: 48pt, height: 44pt, spacing: 0pt)[
    #let pts = ((6pt, 7pt), (42pt, 7pt), (42pt, 37pt), (6pt, 37pt))
    #for (i, j, kind) in ((0, 1, 0), (3, 2, 0), (0, 3, 1), (1, 2, 1), (0, 2, 2), (1, 3, 2)) {
      let a = pts.at(i)
      let b = pts.at(j)
      let count = m.at(kind)
      for k in range(count) {
        let offset = (2 * k - count + 1) * 3pt
        let dx = if kind == 1 { offset } else { 0pt }
        let dy = if kind == 0 { offset } else { 0pt }
        place(top + left, curve(curve.move(a), curve.cubic(
          shift(a, dx, dy), shift(b, dx, dy), b), stroke: 0.95pt + slate))
      }
    }
    #for p in pts { dot(p, 3.1pt, teal, pen: 0.6pt + white) }
  ]
  grid(columns: (auto, 1fr), column-gutter: 12pt, align: horizon,
    sketch, [$(#m.at(0),#m.at(1),#m.at(2))$. #body])
}
#multiplicity((3, 1, 0))[Take two nonadjacent letters as $A$. Each has its own constant bit. Each letter of $B$ sees three copies of one bit and one of the other, forcing equality. The pin forces zero everywhere.]
#multiplicity((2, 1, 1))[Choose the ends of a single edge as $A$. Their constants agree by the shared edge. The sole edge within $B$ is forced to that same value by the zero sums. Again the pin gives uniqueness.]
#multiplicity((2, 2, 0))[In this doubled cycle, opposite letters in $A$ can have independent constants, since each letter of $B$ sees each twice. For adjacent letters in $A$, assign a common constant to all edges touching $A$ and a second constant to both edges within $B$. Either way a nonzero solution survives the pin.]

These exhaust the possibilities up to permutation, proving equivalence in both directions for every possible word.

#pagebreak()
= The parity proof

We prove the binary criterion, keeping its partition and pin. Replace the rules at each ordinary vertex temporarily by equality along a chosen pairing of its four ports. This means two equalities, one per pair; the pairing need not be the two visits. We first count colourings for *any fixed choice* of these pairings.

#lead[Binary space] Let $L$ be the vector space of binary edge assignments with the pin, the chosen pairings, and a zero sum at every mark, including those in $A$. With $o$ ordinary vertices and $2r$ marks there are $2o+4r$ edges. The $2o+2r$ local equations have a dependency: their sum counts each edge twice. Including the pin gives
$ dim L >= (2o+4r) - (2o+2r-1) - 1 = 2r. $

Order the four ports at each mark once and for all. For its port values define
$ phi(x) = (x_1+x_2, x_1+x_3). $
On the zero-sum subspace this vanishes precisely when all four bits agree. Concatenate the readings at $A$ and at $B$ to obtain linear maps $X,Y: L arrow bb(F)_2^(2r)$, respectively. In particular $ker X$ is the solution space of the binary problem with these temporary pairings.

#lead[An identity] Write $Omega$ for the block diagonal matrix with $r$ copies of $J$, where
$ J = mat(0, 1; 1, 0), quad Omega = "diag"(J, dots, J). $
For any $x,y in L$, the two maps satisfy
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

An allowed tuple of $2r$ vectors at $A$ determines a unique colouring before the $B$ test, by applying $X^(-1)$ to each bit. Write $P$ for the matrix of brackets between all pairs of vectors in this tuple. The corresponding bracket matrix at $B$ is $S P S^t$ by bilinearity. Summing $P$ over the $3^r$ tuples gives $Omega$: each diagonal block has the prescribed off-diagonal ones an odd number of times, while across different blocks the choices are independent and each vector slot sums to zero. Hence the output sum is $S Omega S^t = Omega$. The tested entry is one, proving odd~parity.

#lead[Restoring the colour rule] At an ordinary vertex write $P_0$ for the pairing within visits, and $P_1,P_2$ for the other pairings. Modulo two the indicator of the true colour rule is the sum of the equality indicators for $P_1,P_2$. Indeed four identical colours count twice and cancel. A colouring satisfying just one of these pairings has the same two distinct colours at both visits, as required.

#let pairing(i, pairs) = block(width: 88pt, height: 32pt, spacing: 0pt)[
  #let pts = ((37pt, 4pt), (78pt, 4pt), (37pt, 28pt), (78pt, 28pt))
  #label-at((12pt, 16pt), $P_#i$)
  #for (j, pair) in pairs.enumerate() {
    let color = marks.at(j)
    segment(pts.at(pair.first()), pts.at(pair.last()), 1.5pt + color, bridge: true)
    for k in pair { dot(pts.at(k), 3pt, color) }
  }
]
#grid(columns: (1fr,) * 3, align: center,
  pairing(0, ((0, 1), (2, 3))), pairing(1, ((0, 2), (1, 3))), pairing(2, ((0, 3), (1, 2))))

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
  columns: 4, align: center, fill: (_, y) => if y == 1 { wash },
  table.hline(stroke: 0.7pt + teal),
  table.header([$L$], [Word], [Opposite multiplicities], [Test]),
  table.hline(stroke: 0.45pt + hair),
  [$X A B Y$], [$X Y B A X Y B A$], [$(2,2,0)$], text(fill: copper)[Fails],
  [$X B A Y$], [$X Y A B X Y B A$], [$(2,1,1)$], [Passes],
  [$X B Y A$], [$X A Y B X Y B A$], [$(2,1,1)$], [Passes],
  [$B X A Y$], [$X Y A X B Y B A$], [$(2,1,1)$], [Passes],
  [$B X Y A$], [$X A Y X B Y B A$], [$(2,1,1)$], [Passes],
  [$B Y X A$], [$X A X Y B Y B A$], [$(3,1,0)$], [Passes],
  table.hline(stroke: 0.5pt + teal),
))

None has a loop. Only the first fails, so $A<B<Y$. Let $t_i$ be the forward distance from $i$ to $p_i$ on $C$. Unwrap $C$ starting at $i$: the offsets of $A,Y$ are $t_i,2+t_(i+2)$, with no wrap since both lie strictly after $b$ and before $i$. There are at least two steps from $A$ to $Y$, giving $t_(i+2) >= t_i$.

Addition by two cycles through all residues since $n$ is odd. Hence $t_i=t$ is constant and $Y$ is exactly two places after $A$. Thus $B$ immediately follows $A$, giving
$ i+3-t equiv q_(i+3) equiv p_i+1 equiv i+t+1 space (mod n). $
It follows that $t=1$, a common adjacency. This contradiction proves the theorem subject to the lemma. #endproof

#pagebreak()
= The window calculation

We retain the failure hypothesis of Section 6. The aim is to constrain the order on $D$ seen by a short interval on $C$. The main issue is consistency: all tests in that interval have to use the *same* order on the rest of $C$.

== Types and representatives

Take $k$ consecutive names in forward $C$ order and relabel them $0,1,dots,k-1$. On $D$ start at 0 and use the direction in which $0 arrow 1$ has odd length. Record the order $w$ of the window names and the type of the gap following each of them, including the last gap back to 0. For a length $ell$ in edges set
$ g(ell) = cases(1 quad & "if" thin ell=1 comma, 2 quad & "if" thin ell thin "is positive and even,", 3 quad & "if" thin ell thin "is odd and at least three.") $
Write the state as $(w; G)$, with $G$ the list of gap types. These types retain both parity and unit length, so concatenation satisfies $g(ell+m)=g(g(ell)+g(m))$ for positive lengths. Their sum is a lower bound for $n$ of the same parity as $n$. The unique initial state at $k=2$ is $(01;32)$: the forward gap is odd but not a unit, and the other is positive even. In particular $n>=5$.

For a test $0<=a<b<k$ with $b-a in {1,3,5,7}$, the odd $C$ arc lies entirely inside the window. Every name outside the window is on its even arc. The types determine which $D$ arc between $a,b$ is odd and the parity of the position of each recorded name along it. Thus they determine the direction of every odd-arc row step on $D$ from a recorded name. A unit gap determines the next name exactly. A step into a nonunit gap lands on its nearest interior name and immediately exits by its spoke to the even $C$ arc. Conversely a contact on the even $D$ arc can only have come from the window and has known order there.

#lead[Representative] Use actual $D$ gap lengths $1,4,3$ for types $1,2,3$, giving the new interior names fresh labels $k,k+1,dots$ in $D$ order. Temporarily place these labels in increasing order after the window on $C$. Changing a nonunit length by two preserves the parities and the two possible entry directions. Only the nearest name at each end of such a gap can be used.

#let gap(t, len) = block(width: 120pt, height: 45pt, spacing: 0pt)[
  #let p(i) = (60pt + (2 * i - len) * 12pt, 31pt)
  #label-at((60pt, 7pt), text(size: 10.6pt)[Type $#t$, length $#len$])
  #segment(p(0), p(len), 1.1pt + slate)
  #for i in range(len + 1) {
    if i == 0 or i == len { dot(p(i), 4pt, ink) }
    else if i == 1 or i == len - 1 { dot(p(i), 3.4pt, copper) }
    else { dot(p(i), 2.7pt, white, pen: 1pt + slate) }
  }
]
#grid(columns: (1fr,) * 3, align: center, gap(1, 1), gap(2, 4), gap(3, 3))

There is one possible identification to address. An actual gap of length two has just one interior name, represented here by two distinct end labels. No single test can use both: on the odd $D$ arc that interior position has only one mate, and on the even arc it cannot be entered from a window name by a row step. Split the name into two consecutive labels in the exterior $C$ order, in either order, once for all tests. Occurrences at the same end of a gap always keep the same label. Unused labels can be inserted arbitrarily. Thus *one* total exterior order on the representative reproduces every actual word, including when the window fills the row and there are no exterior labels.

#pagebreak()
== Propagating the comparisons

Let $N$ be the representative length, not necessarily $n$. On each row take $a$ as position zero and the odd direction to $b$. Write $d_r$ for the odd length, with $"name"(r,i)$ and $"pos"(r,v)$ inverse tables. Give the corners $a_C,b_C,b_D,a_D$ the respective keys $0,N,2N,3N$. These keys only sort the visits; their differences need not count tour edges.

#let algorithm(name, purpose, ..lines) = block(
  width: 100%, breakable: false, above: 12pt, below: 12pt,
  inset: (y: 7pt, x: 8pt), stroke: (top: 0.65pt + teal, bottom: 0.45pt + hair),
)[
  #set text(size: 10.7pt)
  #set par(justify: false, spacing: 0pt)
  #show strong: set text(fill: teal, weight: "semibold")
  #strong(name)#h(1fr)#text(fill: slate, style: "italic", purpose)
  #v(6pt)
  #grid(columns: (14pt, 1fr), rows: 13.8pt, column-gutter: 10pt, align: (right + horizon, left + horizon),
    ..lines.pos().enumerate().map(((i, line)) => (
      text(size: 8.6pt, fill: slate, str(i + 1)),
      [#h(15pt * line.first())#line.last()],
    )).flatten())
]
#algorithm([Ends$(a,b)$], [Trace the four corners],
  (0, [$E arrow.l$ empty list]),
  (0, [*for* $(j,r,i)$ *in* $[(0,C,0), (1,C,d_C), (2,D,d_D), (3,D,0)]$ *do*]),
  (1, [*repeat*]),
  (2, [$i arrow.l i+1$ *if* $i$ is even, *else* $i-1$]),
  (2, [*if* $i in {0,d_r}$ *then break*]),
  (2, [$v arrow.l "name"(r,i); quad r arrow.l "other"(r); quad i arrow.l "pos"(r,v)$]),
  (2, [*if* $i>d_r$ *then*]),
  (3, [$h arrow.l N-i$ *if* $r=C$, *else* $2N+i-d_D$]),
  (3, [append $(j N,j)$ and $(h,j)$ to $E$; *break*]),
  (0, [*return* $E$ sorted by key]),
)

The tour runs backwards on $C$ from $a$ to $b$, then forward on $D$ from $b$ to $a$ in odd-arc coordinates. The exterior contacts form one interval, with keys $a < h <= a+N-k$ and labels $(a-h) mod N$. It reads in *reverse* exterior order. The prefix and suffix outside it are independent of that order.

Permute a test’s exterior contacts, at most four, in prospective forward $C$ order. Insert their letters in reverse order between the fixed prefix and suffix. For each failing word retain all strict label comparisons in its permutation, one per pair of positions. Call this family of sets $F_(a b)$. With no exterior contacts the sole permutation is empty; it contributes the empty set exactly on failure.

#algorithm([Local(_state_)], [Propagate necessary comparisons],
  (0, [form $F_(a b)$ for all tests in the window]),
  (0, [$R arrow.l$ empty relation on exterior labels]),
  (0, [*repeat*]),
  (1, [$T arrow.l R$]),
  (1, [*for each* family $F_(a b)$ *do*]),
  (2, [$P arrow.l {Q in F_(a b) : Q " contains no reverse of a pair in " R}$]),
  (2, [*if* $P = emptyset$ *then reject*]),
  (2, [$T arrow.l T union$ (intersection of all $Q in P$)]),
  (1, [$R' arrow.l$ transitive closure of $T$]),
  (1, [*if* $R'$ contains a cycle *then reject*]),
  (1, [*if* $R'=R$ *then accept*]),
  (1, [$R arrow.l R'$]),
)

Every comparison added is necessary: a common failing order respecting $R$ induces an option in every $P$ and respects all common consequences and transitivity. Thus rejection is sound. Monotone growth on a finite set gives termination. Acceptance need not certify that a common order exists.

#pagebreak()
== Growing and sliding windows

Let $S_k$ be the retained set of length-$k$ types. Given $S_(k-1)$, generate candidates as follows. In each old type insert the new name $k-1$ into one gap of type $t$, replacing the gap by two with types $u,v in {1,2,3}$ in that order. Require $g(u+v)=t$. Disallow a new unit gap between $k-2$ and $k-1$ in either direction, since these names are adjacent on $C$. The old type is the *prefix*: removing the new name merges the split gaps and recovers it uniquely. Orientation does not change, since the first two names are retained.

To compute the *suffix* of a candidate, remove name 0, merge its incident gaps using $g$, subtract one from each remaining name, and rotate to start at the new 0. If the forward distance to the new 1 is even, reverse the direction. In this operation $(0,w_1,dots,w_m)$ becomes $(0,w_m,dots,w_1)$ and the full list of following gaps is reversed. The result is normalized exactly as a window starting one place later on $C$.

Require the suffix also to be in $S_(k-1)$. Each candidate accepted by the comparison test now gives a directed arrow from its prefix to its suffix, labelled by the candidate itself. Keep parallel arrows distinct. Delete arrows with no incoming arrow at their tail or no outgoing arrow at their head, repeating until stable.

#algorithm([Windows], [Extend, compare and prune],
  (0, [$S_2 arrow.l {(01;32)}$]),
  (0, [*for* $k=3,dots,11$ *do*]),
  (1, [$E arrow.l emptyset$; _tested_ $arrow.l 0$]),
  (1, [*for* $L in S_(k-1)$ *do*]),
  (2, [*for each* admissible gap split $W$ of $L$ *do*]),
  (3, [$H arrow.l$ normalized suffix of $W$]),
  (3, [*if* $H in.not S_(k-1)$ *then continue*]),
  (3, [_tested_ $arrow.l$ _tested_ $+ 1$]),
  (3, [*if* Local$(W)$ accepts *then* add $(L,W,H)$ to $E$]),
  (1, [_local_ $arrow.l |E|$]),
  (1, [*repeat*]),
  (2, [$V arrow.l "tails"(E) inter "heads"(E)$]),
  (2, [$E' arrow.l {(L,W,H) in E : L in V " and " H in V}$]),
  (2, [*if* $E' = E$ *then break*]),
  (2, [$E arrow.l E'$]),
  (1, [$S_k arrow.l {W : (L,W,H) in E}$]),
  (1, [_minimum_ $arrow.l min { "sum of gap types of " W : W in S_k }$]),
)

#lead[Why sliding is safe] Suppose $n>=k$ and all actual windows of length $k-1$ are retained. Each actual length-$k$ window is an admissible split with retained suffix, and its actual common failing order ensures that it passes the local filter. Sliding once around $C$ gives a closed walk of these arrows: the suffix of one window is the prefix of the next. No first deletion of a walk arrow is possible, since both its neighbours on the walk are present. Thus every actual length-$k$ window belongs to $S_k$. The numerical lower bounds on the next page justify $n>=k$ at every application.

#pagebreak()
== The finite calculation and its conclusion

The recurrence gives the following counts. “Tested” counts candidates after the suffix check, “Local” those remaining after comparisons, and “Sliding” those left after the arrow deletions. The minimum refers to the sum of gap types after sliding.

#v(7pt)
#align(center, table(
  columns: 5, align: right, inset: (x: 18pt, y: 5.8pt),
  fill: (_, y) => if y == 9 { wash },
  table.hline(stroke: 0.7pt + teal),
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
  table.hline(stroke: 0.45pt + hair),
  [11], [146], [135], [121], [25],
  table.hline(stroke: 0.75pt + teal),
))
#v(7pt)

#lead[Length and restriction] The initial state gives $n>=5$. After each step the minimum is at least $k+1$, so by induction the failure hypothesis permits the next window. This avoids any assumption that the rows are long. Finally, in *every* one of the 121 states of $S_11$, deleting all but names $0,1,2,3$ and merging their intervening gaps gives
$ (0 thin 1 thin 2 thin 3 ; 3 thin 3 thin 3 thin 2). $
The orientation is unchanged. This says precisely that the first four names occur in their $C$ order with all three successive distances odd and at least three.

#let restriction = block(width: 356pt, height: 112pt, spacing: 0pt)[
  #let p(i, y) = (43pt + 94pt * i, y)
  #let names = ($a$, $x$, $y$, $b$)
  #let neighbours = ((0, 1, $A$), (1, -1, $X$), (2, 1, $Y$), (3, -1, $B$))
  #label-at((6pt, 22pt), $C$)
  #label-at((6pt, 65pt), $D$)
  #segment(p(0, 22pt), p(3, 22pt), 1.2pt + ink)
  #segment(p(0, 65pt), p(3, 65pt), (paint: slate, thickness: 1pt, dash: "dashed"))
  #place(top + left, curve(curve.move(p(3, 65pt)),
    curve.cubic(p(3, 113pt), p(0, 113pt), p(0, 65pt)),
    stroke: (paint: slate, thickness: 1pt, dash: "dashed")))
  #for (i, name) in names.enumerate() {
    segment(p(i, 22pt), p(i, 65pt), 1.15pt + copper)
    dot(p(i, 22pt), 3.8pt, ink)
    dot(p(i, 65pt), 3.8pt, ink)
    label-at(p(i, 8pt), name)
  }
  #for (i, dir, name) in neighbours {
    let q = shift(p(i, 65pt), dir * 20pt, 0pt)
    segment(p(i, 65pt), q, 1.2pt + ink)
    dot(q, 3.2pt, teal)
    label-at(shift(q, 0pt, 11pt), text(fill: teal, name))
  }
  #for i in range(3) {
    label-at(p(i + 0.5, 44pt), text(size: 10pt, fill: slate)[odd, $>= 3$])
  }
  #label-at(p(1.5, 88pt), text(size: 10pt, fill: slate)[even, $>= 2$])
]
#v(8pt)
#align(center, restriction)
#cap(3)[The restriction to $a,x,y,b$. Labels between spokes describe the full gaps on $D$; dashed arcs may contain further names. The neighbours $A,X,Y,B$ are the four used in Section 6.]

As every quadruple starts a window, the window lemma follows. Together with Section 6 and the pair criterion this proves the theorem. #endproof

#lead[Replay] From the project root run `python3 -B checker/check_windows.py`. The standalone script uses only the Python standard library. It generates the states from the initial pair, prints the counts and minima, checks the length bounds and computes the restriction separately for each final state. The table is not an input. In total 2,372 candidates are tested, rather than graphs up to any bound on $n$.

#pagebreak()
== Finding a pair

Once the cyclic orders and their inverses are indexed, each short test takes bounded time: row steps alternate between rows, no path revisits a vertex, and the odd $C$ arc has at most seven edges. Trying the four permitted distances at each name therefore finds a passing pair in linear time. The parity argument establishes existence of an extension; the time bound concerns only finding the pair.

#lead[An example on 51 names] Take $C$ numerical modulo 51 and form $D$ by concatenating the triples
$ (6i, 6i+13, 6i+35) quad "modulo" 51, quad 0 <= i < 17. $
Translation by six preserves both cycles and has three orbits, represented by $0,1,2$. Label the corners $0,1,2,3$ in tour order. Step one gives `3223` at all three starts. The two letters do not alternate.

#let chord-word(a, b, word) = block(width: 180pt, height: 176pt, spacing: 0pt)[
  #let center = (90pt, 75pt)
  #let p(i, r: 48pt) = radial(center, r, i, 8)
  #dot(center, 48pt, white, pen: 0.95pt + slate)
  #for (i, color) in marks.enumerate() {
    let ends = range(8).filter(j => word.at(j) == str(i))
    segment(p(ends.first()), p(ends.last()), 1.6pt + color, bridge: true)
    for j in ends {
      dot(p(j), 3.8pt, color, pen: 0.8pt + white)
      label-at(p(j, r: 60pt), text(weight: "semibold", fill: color, str(i)))
    }
  }
  #label-at((90pt, 154pt), [$a=#a$, $b=#b$])
  #label-at((90pt, 171pt), text(size: 12pt, tracking: 0.15em, number-width: "tabular", word))
]
#grid(columns: (1fr, 1fr), align: center, row-gutter: 12pt,
  chord-word(0, 3, "02131203"), chord-word(1, 4, "02031213"),
  chord-word(2, 5, "01230123"), chord-word(0, 5, "03201213"))
#v(6pt)
#cap(4)[Read clockwise from the top. Each chord joins the two occurrences of one corner label. The three step-three words have doubled four-cycles as adjacency multigraphs. In the step-five word at bottom right, only $03$ and $12$ are doubled.]

All three tests at step three therefore fail, while step five at 0 passes. Thus steps one and three alone do not suffice for this test. This does not exclude other covers using those steps.

#pagebreak()
= The formal proof

Lean’s kernel checks both parts of the proof: extending a passing pair and finding one.

#lead[Statement] Number each row modulo $n$. The permutation $e$ joins position $i$ on $C$ to position $e(i)$ on $D$. A rim edge has a row and a starting position; a spoke has its name $i$. For #box[$G =$ `BF.cyclePermutation e`], the theorem `BF.bergeFulkerson` proves
$ exists M : "Fin" 6 arrow G."Subgraph", quad "IsPerfectMatchingCover" space G space 6 space 2 space M. $
This is the predicate `BergeFulkersonConjecture.IsPerfectMatchingCover` from Google DeepMind’s _Formal Conjectures_.#footnote[#h(0.3em)Google DeepMind, #link("https://github.com/google-deepmind/formal-conjectures/blob/c21cc968d1954a9062fcfd7b5ffdb8869b164392/FormalConjectures/Wikipedia/BergeFulkersonConjecture.lean")[“The Berge–Fulkerson conjecture,”] _Formal Conjectures_, revision `c21cc968d195`.] Each $M_i$ satisfies Mathlib’s `SimpleGraph.Subgraph.IsPerfectMatching`. Every edge of $G$ lies in $M_i$ for exactly two indices $i$. For odd $n$, `BF.oddCover` gives the short pair in the *same* family.

#lead[Extension] Cut the tour just after the pinned edge. Use a jump $u_i$ at both ends of each chord $i$, including ordinary chords. The incoming bit at a visit is the sum of all earlier jumps. Let $(T u)_i$ be the difference of the incoming bits at $i$. The three pairings at an ordinary chord correspond to
$ u_i = 0, quad (T u)_i = 0, quad (T u)_i = u_i. $
The first pairs visits internally. Summing the change in a product of two bits around the tour gives
$ sum_i (u_i (T v)_i + v_i (T u)_i) = 0. $
The terms $u_i v_i$ occur twice. This is the conservation identity of Section 5 in jump coordinates. The parity proof in `BF.extension` can use the two bit columns of a local two-by-two matrix in place of its rows: transposition preserves its determinant. `BF.tourLemma` applies the result to the ordered visits. `BF.completePair` lifts the colours through the residual paths, restores both single-spoke matchings and undoes the changes of coordinates.

#lead[Windows] Lean keeps both directions on $D$. For each ordered pair of distinct window names it stores the parity of the forward distance and the two possibilities for adjacency. Three names $x,y,z$ occur in this cyclic order exactly when
$ d(x,y) + d(y,z) equiv d(x,z) mod 2, $
where $d$ is forward distance on $D$: the two sides differ by zero or the odd number $n$. This recovers the comparisons used by a trace. Overlapping windows leave only the extreme pair undecided. A missing successor among the recorded names proves there is room for the next window.

For each overlap the kernel checks all four types of the missing pair. A transition must contradict the order or the failed tests, increase an integer potential, or survive at equal potential. A closed walk cannot increase, so all its transitions survive. This certifies the deletions without trusting the program that found them. The final check forces $A<B<Y$ of Section 6. Thus `BF.shortTrial` gives a passing test and `BF.realize` converts it to a trace on the given rows.
