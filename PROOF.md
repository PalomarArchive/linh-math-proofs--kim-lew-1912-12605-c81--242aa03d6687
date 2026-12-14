# A Counterexample to a Conjecture of Kim and Lew on Bounded-Independence Complexes

- **Author:** Linh V. H. Le (`Unaffiliated, USA`, ORCID `0009-0009-4743-5806`)
- **Repository:** <https://github.com/linh-math-proofs/kim-lew-1912-12605-c81>
- **Source problem:** arXiv:1912.12605
- **Zenodo DOI:** <https://doi.org/10.5281/zenodo.24918282>
- **Canonical files:** [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) · [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) · [`CITATION.cff`](CITATION.cff)

---
## Abstract

Let $G = (V, E)$ be a graph, $n \ge 1$ an integer, and $I_n(G)$ the simplicial complex of subsets of $V(G)$ that do not contain an independent set of size $n$. Kim and Lew (*Israel J.\ Math.*\ **249**, 2022) conjectured that for each graph $G$ with maximum degree at most $\Delta$ and each independent set $A \subseteq V$ with $|A| = n - 1$, the collapsibility number of the link $\lk(I_n(G), A)$ is at most $\lfloor (n - 1)\Delta / 2 \rfloor$ (Conjecture~8.1). We present a connected $10$-vertex $3$-regular graph $G$ and a $3$-element independent set $A$ such that $\lk(I_4(G), A)$ is homotopy equivalent to $S^4$ and has collapsibility number $5 > 4 = \lfloor (4 - 1) \cdot 3 / 2 \rfloor$, which serves as a counterexample to this conjecture and is simultaneously the smallest counterexample in $n$, $\Delta$, and $|V|$. Taking $k$ disjoint copies of $G$ yields $3$-regular graphs with $n = 3k + 1$ for every $k \ge 1$ for which the collapsibility number of the link is $5k$, a value that exceeds $\lfloor (n - 1)\Delta / 2 \rfloor = \lfloor 9k / 2 \rfloor$ by $\lceil k / 2 \rceil$.

## Introduction

An (abstract) *simplicial complex* $X$ on a finite set of vertices $V$ is a collection $X \subseteq 2^V$ of subsets of $V$ that is closed under taking subsets: for all $\tau \in X$ and $\sigma \subseteq \tau$, we have $\sigma \in X$. The set of all subsets of $U \subseteq V$ is denoted by $2^U$ and forms the complete simplex on $U$. We distinguish the *void complex* $\emptyset$ (with no faces) from the *empty complex* $\{\emptyset\}$ (with the unique face $\emptyset$). The dimension of $\sigma \in X$ is $\dim(\sigma) = |\sigma| - 1$, and $\dim(X) = \max_{\sigma \in X} \dim(\sigma)$ when $X \neq \emptyset$. A *missing face* of $X$ is a subset $\tau \subseteq V$ with $\tau \notin X$ whose proper subsets all belong to $X$. The *link* of $\tau \subseteq V$ in $X$ is $\lk(X, \tau) = \{\sigma \in X : \sigma \cap \tau = \emptyset \text{ and } \sigma \cup \tau \in X\}$, and the *join* of two simplicial complexes $K$ and $L$ on disjoint vertex sets is $K * L = \{\sigma \cup \tau : \sigma \in K,\; \tau \in L\}$.

Following Wegner~\cite{Weg75}, a face $\sigma \in X$ is a *free face* of $X$ if it lies in a unique maximal face $\tau$ of $X$ (allowing $\sigma = \tau$, as well as $\sigma = \emptyset$ when $X = 2^U$). For an integer $d \ge 0$, if $\sigma$ is a free face of $X$ with $|\sigma| \le d$ and unique maximal superface $\tau$, then $X' = X \setminus \{\eta \in X : \sigma \subseteq \eta \subseteq \tau\}$ is obtained from $X$ by an *elementary $d$-collapse*, written $X \xrightarrow{\sigma} X'$. The complex $X$ is *$d$-collapsible* if a finite sequence of elementary $d$-collapses $X = X_0 \xrightarrow{\sigma_0} X_1 \xrightarrow{\sigma_1} \cdots \xrightarrow{\sigma_{r-1}} X_r = \emptyset$ reduces $X$ to the void complex $\emptyset$, and its *collapsibility number* $C(X)$ is the least integer $d \ge 0$ for which $X$ is $d$-collapsible. By Wegner's Lemma~\cite{Weg75}, $C(X) \ge L(X)$, where the *Leray number* $L(X)$ is the least integer $d \ge 0$ such that $\tilde{H}_i(Y; \mathbb{Q}) = 0$ for every induced subcomplex $Y$ of $X$ and all $i \ge d$.

Let $G = (V, E)$ be a finite simple undirected graph, with open neighborhoods $N_G(v)$, degrees $\deg_G(v) = |N_G(v)|$, and independence number $\alpha(G)$. Motivated by Kalai and Meshulam's topological colorful Helly theorem~\cite{KM05} and the rainbow independent set problem of Aharoni, Briggs, Kim, and Kim~\cite{ABKK23}, Kim and Lew~\cite{KL22} studied the *bounded-independence complex* $I_n(G) = \{U \subseteq V : \alpha(G[U]) < n\}$ ($n \ge 1$), whose faces are the vertex subsets containing no independent set of size $n$ in $G$. After disproving $C(I_n(G)) \le \lceil (\Delta + 1)/2 \rceil (n - 1)$ on $3$-regular graphs via the dodecahedron, they proved $C(\lk(I_n(G), A)) \le \lfloor (n - 1)\Delta / 2 \rfloor$ for claw-free graphs of maximum degree at most $\Delta$~\cite[Proposition~5.5]{KL22} and posed the following conjecture (which would settle the bounded-degree rainbow independent set conjecture of~\cite{ABKK23}---\cite[Conjecture~1.3]{KL22}---for even $\Delta$ via the proof of~\cite[Theorem~1.9]{KL22}):

**Conjecture (Kim and Lew~{\cite[Conjecture~8.1).** {KL22}}]
Let $G = (V, E)$ be a graph with maximum degree at most $\Delta$, let $n \ge 1$ be an integer, and let $A$ be an independent set of size $n - 1$ in $G$. Then
\[
C(\lk(I_n(G), A)) \le \left\lfloor \frac{(n - 1)\Delta}{2} \right\rfloor.
\]

We show that Conjecture~(conj:kimlew) is false, establish the exact minimal parameters of a counterexample, and construct an infinite family with an unbounded linear gap.

**Theorem.** 
Conjecture~(conj:kimlew) fails as follows:

- There exist a connected $3$-regular graph $G$ on $10$ vertices and an independent set $A \subseteq V(G)$ of size $3$ such that $X := \lk(I_4(G), A)$ satisfies $C(X) = 5 > 4 = \lfloor (4 - 1) \cdot 3 / 2 \rfloor$.

- The parameters $(n, \Delta, |V|) = (4, 3, 10)$ are simultaneously minimal: Conjecture~(conj:kimlew) holds whenever $n \le 3$, $\Delta \le 2$, or $|V| \le 9$.

- For every integer $k \ge 1$, the disjoint union $G^{(k)}$ of $k$ copies of $G$ and the union $A^{(k)}$ of the corresponding $3$-element independent sets ($n = 3k + 1$, $\Delta = 3$, $|V(G^{(k)})| = 10k$) satisfy $C(\lk(I_{3k+1}(G^{(k)}), A^{(k)})) = 5k = \lfloor 9k / 2 \rfloor + \lceil k / 2 \rceil$, where $\lfloor (n - 1)\Delta / 2 \rfloor = \lfloor 9k / 2 \rfloor$.

The obstruction in Theorem~(thm:main) sits at the edge of~\cite[Proposition~5.5]{KL22}: a claw center $c$ is adjacent to all $3$ elements of $A$, and three triangles incident to $A$ are linked into a $6$-cycle; on the remaining $7$ vertices, $\lk(I_4(G), A)$ has only two missing faces, both $3$-faces (sets of size $4$) containing $c$. Collapsing the $5$-simplex $V(G) \setminus (A \cup \{c\})$ via a free $2$-face causes $|X|$ to deformation retract onto $S^1 * S^2 \cong S^4$. Two homologous $12$-facet triangulated $4$-spheres sit inside $X$, and at least one of them remains after each elementary $4$-collapse. (Conjecture~1.3 of~\cite{KL22}, due to~\cite{ABKK23}, is not affected, as there are only two independent $4$-sets in $G$.)

## The \texorpdfstring{$10$
{10}-vertex counterexample}

Start from a $6$-cycle $(u_1, u_2, u_3, u_4, u_5, u_6)$. Add three vertices $a_1, a_2, a_3$ adjacent to $\{u_1, u_2\}$, $\{u_3, u_4\}$, and $\{u_5, u_6\}$, respectively, and add a vertex $c$ adjacent to $a_1, a_2, a_3$ (Figure~(fig:witness)). The resulting $10$-vertex planar graph $G = (V, E)$---equivalently obtained by truncating three vertices of $K_4$---is connected and $3$-regular ($\Delta = 3$), with independent set $A := \{a_1, a_2, a_3\}$ of size $3 = n - 1$ ($n = 4$).

Set $P := \{u_1, u_3, u_5\}$, $Q := \{u_2, u_4, u_6\}$, $\Omega := P \cup Q$, and $W := \{c\} \cup \Omega = V \setminus A$ ($|W| = 7$, $|\Omega| = 6$), and set $M_1 := \{c\} \cup P = \{c, u_1, u_3, u_5\}$ and $M_2 := \{c\} \cup Q = \{c, u_2, u_4, u_6\}$.

**Lemma.** 
Let $X := \lk(I_4(G), A)$.

- A $4$-element subset $I \subseteq V$ is independent in $G$ if and only if $I \in \{M_1, M_2\}$.

- $X = \{\sigma \subseteq W : M_1 \not\subseteq \sigma \text{ and } M_2 \not\subseteq \sigma\}$.

- Every face $\eta \in X$ satisfies $|\eta| \le 6$, with $|\eta| = 6$ if and only if $\eta = \Omega$. The remaining maximal faces of $X$ are the nine $5$-element sets $W \setminus \{p, q\}$ for $(p, q) \in P \times Q$.

\begin{figure}[tbp]
\centering
\begin{tikzpicture}[scale=0.88,
  vtx/.style={circle,fill=black,inner sep=1.5pt},
  avtx/.style={circle,draw=black,thick,fill=white,inner sep=1.9pt}]
  \coordinate (c) at (0,0);
  \coordinate (a1) at (90:1.12);
  \coordinate (a2) at (330:1.12);
  \coordinate (a3) at (210:1.12);
  \coordinate (u1) at (118:2.12);
  \coordinate (u2) at (62:2.12);
  \coordinate (u3) at (358:2.12);
  \coordinate (u4) at (302:2.12);
  \coordinate (u5) at (238:2.12);
  \coordinate (u6) at (182:2.12);
  \fill[black!5] (a1) -- (u1) -- (u2) -- cycle;
  \fill[black!5] (a2) -- (u3) -- (u4) -- cycle;
  \fill[black!5] (a3) -- (u5) -- (u6) -- cycle;
  \draw[thick] (u1) -- (u2) -- (u3) -- (u4) -- (u5) -- (u6) -- cycle;
  \draw[thick] (a1) -- (u1) (a1) -- (u2);
  \draw[thick] (a2) -- (u3) (a2) -- (u4);
  \draw[thick] (a3) -- (u5) (a3) -- (u6);
  \draw[thick] (c) -- (a1) (c) -- (a2) (c) -- (a3);
  \node[vtx,label={[font=\small,inner sep=2.5pt]150:$c$}] at (c) {};
  \node[avtx,label={[font=\small,inner sep=2.5pt]-12:$a_1$}] at (a1) {};
  \node[avtx,label={[font=\small,inner sep=2.5pt]222:$a_2$}] at (a2) {};
  \node[avtx,label={[font=\small,inner sep=2.5pt]-42:$a_3$}] at (a3) {};
  \node[vtx,label={[font=\small,inner sep=2.5pt]120:$u_1$}] at (u1) {};
  \node[vtx,label={[font=\small,inner sep=2.5pt]60:$u_2$}] at (u2) {};
  \node[vtx,label={[font=\small,inner sep=2.5pt]0:$u_3$}] at (u3) {};
  \node[vtx,label={[font=\small,inner sep=2.5pt]-60:$u_4$}] at (u4) {};
  \node[vtx,label={[font=\small,inner sep=2.5pt]-120:$u_5$}] at (u5) {};
  \node[vtx,label={[font=\small,inner sep=2.5pt]180:$u_6$}] at (u6) {};
\end{tikzpicture}
\caption{The $10$-vertex $3$-regular graph $G$, with $A = \{a_1, a_2, a_3\}$ (open circles) and triangles $T_i = \{a_i, u_{2i-1}, u_{2i}\}$ ($i = 1, 2, 3$) shaded.}

\end{figure}

**Proof.** 
(i) Neither $P$ nor $Q$ spans an edge of the $6$-cycle $(u_1, \dots, u_6)$, and $N_G(c) = A$ is disjoint from $\Omega$, so $M_1$ and $M_2$ are independent sets of size $4$. Conversely, $V$ partitions into $\{c\}$ and the three triangles $T_i = \{a_i, u_{2i-1}, u_{2i}\}$ ($i = 1, 2, 3$). Any independent set $I$ of size $4$ contains at most one vertex from each of these four cliques, so $c \in I$ and $|I \cap T_i| = 1$ for $i = 1, 2, 3$. Since $c$ is adjacent to $a_1, a_2, a_3$, we have $I \setminus \{c\} \subseteq \Omega$. Thus $I \setminus \{c\}$ is an independent $3$-set of the induced $6$-cycle $G[\Omega] = (u_1, \dots, u_6)$, forcing $I \setminus \{c\} \in \{P, Q\}$ and $I \in \{M_1, M_2\}$.

(ii) By definition, $\sigma \in X$ if and only if $\sigma \cap A = \emptyset$ (i.e., $\sigma \subseteq W$) and $\sigma \cup A$ contains no independent $4$-set of $G$ (which also implies $\sigma \in I_4(G)$). Since $M_1, M_2 \subseteq W$ are disjoint from $A$, part~(i) shows that $\sigma \cup A$ contains an independent $4$-set if and only if $M_1 \subseteq \sigma$ or $M_2 \subseteq \sigma$.

(iii) Since $M_1 \subseteq W$, $W \notin X$ and $|\eta| \le 6$ for all $\eta \in X$. The $6$-subsets of $W$ are $W \setminus \{x\}$ ($x \in W$): $x = c$ gives $\Omega \in X$, whereas $M_2 \subseteq W \setminus \{x\} \notin X$ for $x \in P$ and $M_1 \subseteq W \setminus \{x\} \notin X$ for $x \in Q$. Any $\eta \in X$ with $c \in \eta$ omits some $p \in P$ and $q \in Q$, so $\eta \subseteq W \setminus \{p, q\} \in X$, which is maximal in $X$ as $c \notin \Omega$.

We give an elementary proof that $C(X) = 5$, and explain its topological meaning in Remark~(rem:topology). Define the two $12$-element families:
\[
Z_1 := \{W \setminus \{p, y\} : p \in P,\; y \in Q \cup \{c\}\}, \qquad Z_2 := \{W \setminus \{x, q\} : x \in P \cup \{c\},\; q \in Q\}.
\]
Since $P \cap (Q \cup \{c\}) = \emptyset$, each $W \setminus \{p, y\} \in Z_1$ has size $5$, omits $p \in M_1$ and $y \in M_2$, and hence lies in $X$ by Lemma~(lem:link)(ii); symmetrically, $Z_2 \subseteq X$.

**Lemma.** 
Let $Y \subseteq X$ be a simplicial complex satisfying $Z_1 \subseteq Y$ or $Z_2 \subseteq Y$. If $Y \xrightarrow{\sigma} Y'$ is an elementary $4$-collapse, then $Y' \subseteq X$ is a simplicial complex satisfying $Z_1 \subseteq Y'$ or $Z_2 \subseteq Y'$.

**Proof.** 
Let $\tau$ be the unique maximal face of $Y$ containing $\sigma$, with $|\sigma| \le 4$ and $Y' = \{\eta \in Y : \neg (\sigma \subseteq \eta \subseteq \tau)\}$. Every face of the finite complex $Y$ extends to a maximal face of $Y$. If $\eta \in Y'$ and $\alpha \subseteq \eta$, then $\alpha \in Y$; if $\sigma \subseteq \alpha \subseteq \tau$, extending $\eta$ to a maximal face $\tau'$ of $Y$ gives $\sigma \subseteq \alpha \subseteq \eta \subseteq \tau'$, forcing $\tau' = \tau$ and $\sigma \subseteq \eta \subseteq \tau$, contradicting $\eta \in Y'$. Thus $Y' \subseteq X$ is downward-closed.

By Lemma~(lem:link)(iii), $|\tau| \le 6$. We verify $Z_1 \subseteq Y'$ or $Z_2 \subseteq Y'$ according to $|\tau|$:

- *Case 1: $|\tau| \le 4$.* Pick $i \in \{1, 2\}$ with $Z_i \subseteq Y$; each $\eta \in Z_i$ has $|\eta| = 5 > |\tau|$, so $\eta \not\subseteq \tau$ and $Z_i \subseteq Y'$.

- *Case 2: $|\tau| = 5$.* Fix $i \in \{1, 2\}$ with $Z_i \subseteq Y$. Suppose some $\eta \in Z_i$ satisfies $\sigma \subseteq \eta \subseteq \tau$. Since $|\eta| = 5 = |\tau|$, we have $\tau = \eta \in Z_i$. By symmetry between $(P, Z_1)$ and $(Q, Z_2)$, assume $i = 1$ and write $\tau = W \setminus \{p, y\}$ ($p \in P$, $y \in Q \cup \{c\}$). As $|\sigma| \le 4 < |\tau|$, choose $v \in \tau \setminus \sigma \subseteq W \setminus \{p, y\}$, and set $\tau'' := W \setminus \{v, y\}$ if $v \in P$, or $\tau'' := W \setminus \{p, v\}$ if $v \in Q \cup \{c\}$. Then $\tau'' \in Z_1 \subseteq Y$, $\tau'' \neq \tau$ (since $p \in \tau'' \setminus \tau$ or $y \in \tau'' \setminus \tau$), and $\sigma \subseteq \tau \setminus \{v\} \subseteq \tau''$. Extending $\tau''$ to a maximal face $\tau'$ of $Y$ yields $\sigma \subseteq \tau'$, so uniqueness of $\tau$ gives $\tau'' \subseteq \tau' = \tau$; as $|\tau''| = 5 = |\tau|$, this forces $\tau'' = \tau$, a contradiction; hence $Z_i \subseteq Y'$.

- *Case 3: $|\tau| = 6$.* By Lemma~(lem:link)(iii), $\tau = \Omega \in Y$. Here $Z_1 \cap Z_2 = \{W \setminus \{p, q\} : p \in P,\; q \in Q\} \subseteq Y$, and each $W \setminus \{p, q\}$ is maximal in $X$ (hence in $Y$) by Lemma~(lem:link)(iii). If $P \not\subseteq \sigma$ and $Q \not\subseteq \sigma$, picking $p \in P \setminus \sigma$ and $q \in Q \setminus \sigma$ gives $\sigma \subseteq \Omega \setminus \{p, q\} \subseteq W \setminus \{p, q\}$, contradicting that $\Omega$ is the unique maximal superface of $\sigma$ in $Y$. Hence $P \subseteq \sigma$ or $Q \subseteq \sigma$. If $P \subseteq \sigma$, then $Z_1 \subseteq Y$ (as $W \setminus \{p, c\} = \Omega \setminus \{p\} \in Y$ and $Z_1 \cap Z_2 \subseteq Y$), and every $\eta = W \setminus \{p, y\} \in Z_1$ misses $p \in P \subseteq \sigma$, so $\sigma \not\subseteq \eta$ and $Z_1 \subseteq Y'$. Symmetrically, if $Q \subseteq \sigma$, then $Z_2 \subseteq Y'$.\qedhere

**Proposition.** 
The complex $X = \lk(I_4(G), A)$ satisfies $C(X) = 5$.

**Proof.** 
Since $Z_1 \subseteq X$, Lemma~(lem:invariant) implies by induction that every subcomplex $Y$ obtained from $X$ by elementary $4$-collapses satisfies $Z_1 \subseteq Y$ or $Z_2 \subseteq Y$. Since $Z_1$ and $Z_2$ are nonempty, $\emptyset$ is unreachable, so $C(X) \ge 5$. Conversely, since $P \cup \{c\} = M_1 \notin X$, every face of $X$ containing $P$ avoids $c$ and lies in $\Omega$. Thus $P$ ($|P| = 3 \le 5$) is a free face of $X$ with unique maximal superface $\Omega$, and the elementary $3$-collapse $X \xrightarrow{P} X'$ leaves $X' = \{\sigma \subseteq W : P \not\subseteq \sigma \text{ and } M_2 \not\subseteq \sigma\}$. Every $\sigma \in X'$ omits at least one vertex of $P$ and one of $M_2 = \{c\} \cup Q$, so $|\sigma| \le 7 - 2 = 5$. Collapsing the remaining faces of $X'$ in non-increasing order of cardinality via $\sigma = \tau$ reduces $X'$ to $\emptyset$ by elementary $5$-collapses (cf.~\cite[Lemma~3.8]{KL22}), giving $C(X) = 5$.

**Remark (Homotopy type versus homeomorphism, and Alexander duality).** 
Write $\partial 2^S = 2^S \setminus \{S\}$ for the boundary complex of the simplex on $S$. The subcomplex $X'$ in the proof of Proposition~(prop:cx5) is the simplicial join $X' = \partial 2^P * \partial 2^{Q \cup \{c\}}$, whose facet set is $Z_1$. Since $|P| = 3$ and $|Q \cup \{c\}| = 4$, the geometric realizations $|\partial 2^P| \cong S^1$ and $|\partial 2^{Q \cup \{c\}}| \cong S^2$ join to give a homeomorphism $|X'| \cong S^1 * S^2 \cong S^4$ (and symmetrically $Z_2$ is the facet set of $\partial 2^{P \cup \{c\}} * \partial 2^Q$, also homeomorphic to $S^4$). The elementary collapse $X \xrightarrow{P} X'$ induces a strong deformation retraction of $|X|$ onto $|X'|$, so $|X|$ is *homotopy equivalent* to $S^4$ ($|X| \simeq S^4$). However, $|X|$ is *not* homeomorphic to $S^4$: $X$ is non-pure of dimension $5$, with $|X|$ obtained by attaching the $4$-disk $|2^{\{c\}} * \lk(X, c)| = |2^{\{c\}} * (\partial 2^P * \partial 2^Q)| \cong D^4$ to the $5$-simplex $|2^\Omega| \cong D^5$ along the equatorial $3$-sphere $|\lk(X, c)| \cong S^3 \subset \partial |2^\Omega|$, so interior points of $|2^\Omega|$ have neighborhoods homeomorphic to $\mathbb{R}^5$ whereas interior points of the nine $4$-simplices $|2^{W \setminus \{p, q\}}|$ have neighborhoods homeomorphic to $\mathbb{R}^4$.

On $W$ ($|W| = 7$), the combinatorial Alexander dual $D(X) = \{\sigma \subseteq W : W \setminus \sigma \notin X\} = 2^Q \cup 2^P$ is the union of two vertex-disjoint $2$-simplices ($|D(X)| = |2^Q| \sqcup |2^P| \simeq S^0$). Combinatorial Alexander duality~\cite{BT09} (see~\cite[Theorem~2.4]{KL22}) therefore gives $\tilde{H}_4(X; \mathbb{Q}) \cong \tilde{H}_0(D(X); \mathbb{Q}) \cong \mathbb{Q}$ and $\tilde{H}_i(X; \mathbb{Q}) = 0$ for $i \neq 4$, so Wegner's inequality $C(X) \ge L(X) \ge 5$ recovers the lower bound in Proposition~(prop:cx5) homologically.

## Parameter minimality and unbounded gap

We now prove parts~(ii) and~(iii) of Theorem~(thm:main), using two bounds from~\cite{KL22} for a complex $K$ on vertex set $U$: if all missing faces of $K$ have dimension at most $d$ (size at most $d + 1$), then $C(K) \le \lfloor \frac{d}{d+1}|U| \rfloor$~\cite[Proposition~3.5]{KL22}; and $C(K) \le \dim(K) + 1 \le |U|$~\cite[Lemma~3.8]{KL22}.

**Proposition.** 
Conjecture~(conj:kimlew) holds whenever $\Delta \le 2$, $n \le 3$, or $|V| \le 9$.

**Proof.** 
Let $G = (V, E)$ have maximum degree at most $\Delta$, let $n \ge 1$, and let $A \subseteq V$ be an independent set of size $n - 1$; set $K := \lk(I_n(G), A)$. Any $v \in V \setminus (A \cup N_G(A))$ satisfies $A \cup \{v\} \notin I_n(G)$ and hence $v \notin K$, so the vertex set $W'$ of $K$ satisfies $W' \subseteq N_G(A) \subseteq V \setminus A$.

If $\Delta \le 2$, then $G$ is claw-free, so $C(K) \le \lfloor (n - 1)\Delta / 2 \rfloor$ by~\cite[Proposition~5.5]{KL22}. For $n = 1$, $A = \emptyset$ and $K = I_1(G) = \{\emptyset\}$ has $C(K) = 0$. For $n = 2$, $A = \{a_1\}$ and $K$ is a flag complex on $W' \subseteq N_G(a_1)$ (missing faces have size at most $2$), so~\cite[Proposition~3.5]{KL22} gives $C(K) \le \lfloor |N_G(a_1)| / 2 \rfloor \le \lfloor \Delta / 2 \rfloor$. For $n = 3$, $|A| = 2$, so every vertex outside $A$ has at most $|A| = 2$ neighbors in $A$; the proof of~\cite[Proposition~5.5]{KL22} (via~\cite[Lemma~5.4, Proposition~3.5, and Lemma~3.6]{KL22}; see also the proof of~\cite[Proposition~5.6]{KL22}) relies only on this condition and yields $C(K) \le \lfloor 2\Delta / 2 \rfloor = \Delta$ for all graphs.

Assume finally that $|V| \le 9$, $\Delta \ge 3$, and $n \ge 4$. If $n = 4$, then $|A| = 3$ and $|W'| \le |V \setminus A| \le 6$; every missing face $\tau$ of $K$ has the form $I \setminus A$ for an independent $4$-set $I \subseteq \tau \cup A$, so $|\tau| \le 4$ (dimension at most $3$), and~\cite[Proposition~3.5]{KL22} gives $C(K) \le \lfloor \frac{3}{4}|W'| \rfloor \le \lfloor \frac{18}{4} \rfloor = 4 \le \lfloor 3\Delta / 2 \rfloor$. If $n \ge 5$, then $|W'| \le |V| - (n - 1) \le 10 - n \le 5 < 6 \le \lfloor (n - 1)\Delta / 2 \rfloor$, whence $C(K) \le |W'| < \lfloor (n - 1)\Delta / 2 \rfloor$~\cite[Lemma~3.8]{KL22}.

**Lemma.** 
For any simplicial complexes $K$ and $L$ on disjoint vertex sets, $C(K * L) \le C(K) + C(L)$.

**Proof.** 
Set $d_1 = C(K)$ and $d_2 = C(L)$, and fix elementary $d_2$-collapses $L = L_0 \xrightarrow{\mu_0} L_1 \xrightarrow{\mu_1} \cdots \xrightarrow{\mu_{r-1}} L_r = \emptyset$, where $\mu_j$ has unique maximal superface $\nu_j$ in $L_j$ and $|\mu_j| \le d_2$. By induction along $K$ (with $\emptyset * L = \emptyset$), it suffices to show that for an elementary $d_1$-collapse $K \xrightarrow{\sigma} K'$ ($|\sigma| \le d_1$, unique maximal superface $\tau$ in $K$), $K * L$ reduces to $K' * L$ by elementary $(d_1 + d_2)$-collapses.

Define $M_j := (K' * L) \cup (K * L_j)$ for $0 \le j \le r$, so $M_0 = K * L$ and $M_r = K' * L$. Fix $0 \le j < r$. No face $\alpha \in K'$ contains $\sigma$ (else extending $\alpha$ in $K$ forces $\sigma \subseteq \alpha \subseteq \tau$, contradicting $\alpha \in K'$), and since $V(K) \cap V(L) = \emptyset$, no face of $K' * L$ contains $\sigma$. Hence every $\xi \in M_j$ containing $\sigma \cup \mu_j$ lies in $K * L_j$, so $\xi = \alpha \cup \beta$ with $\sigma \subseteq \alpha \in K$ and $\mu_j \subseteq \beta \in L_j$, forcing $\alpha \subseteq \tau$ and $\beta \subseteq \nu_j$; the same check shows that $\tau \cup \nu_j \in K * L_j$ is maximal in $M_j$. Thus $\sigma \cup \mu_j$ ($|\sigma \cup \mu_j| \le d_1 + d_2$) is a free face of $M_j$ with unique maximal superface $\tau \cup \nu_j$, and $M_j \xrightarrow{\sigma \cup \mu_j} M_j'$ removes $(K \setminus K') * (L_j \setminus L_{j+1})$, leaving $M_{j+1}$.

**Proposition.** 
For every integer $k \ge 1$, let $G^{(k)} = G_1 \sqcup \cdots \sqcup G_k$ be the disjoint union of $k$ copies of $G$, and let $A^{(k)} = A_1 \sqcup \cdots \sqcup A_k$ be the union of their $3$-element independent sets. With $X_j = \lk(I_4(G_j), A_j) \cong X$, we have $\lk(I_{3k+1}(G^{(k)}), A^{(k)}) = X_1 * \cdots * X_k$ and $C(\lk(I_{3k+1}(G^{(k)}), A^{(k)})) = 5k$.

**Proof.** 
For $\sigma = \sigma_1 \sqcup \cdots \sqcup \sigma_k$ with $\sigma_j \subseteq V(G_j) \setminus A_j$, each $A_j$ is an independent $3$-set in $G_j$, so $\alpha(G_j[\sigma_j \cup A_j]) \ge 3$. As $G_1, \dots, G_k$ are disjoint, $\alpha(G^{(k)}[\sigma \cup A^{(k)}]) = \sum_{j=1}^k \alpha(G_j[\sigma_j \cup A_j]) < 3k + 1$ holds if and only if $\alpha(G_j[\sigma_j \cup A_j]) = 3$ (i.e., $\sigma_j \in X_j$) for all $j$, so $\lk(I_{3k+1}(G^{(k)}), A^{(k)}) = X_1 * \cdots * X_k \cong X^{*k}$.

By Lemma~(lem:join) and Proposition~(prop:cx5), $C(X^{*k}) \le k\,C(X) = 5k$. Conversely, $\tilde{H}_4(X; \mathbb{Q}) \cong \mathbb{Q}$ (Remark~(rem:topology)) and the K\"unneth formula for joins~\cite[(9.12)]{Bjo95} (see~\cite[Theorem~2.2]{KL22}) yield $\tilde{H}_{5k-1}(X^{*k}; \mathbb{Q}) \cong \tilde{H}_4(X; \mathbb{Q})^{\otimes k} \cong \mathbb{Q} \neq 0$, so Wegner's Lemma~\cite{Weg75} (see~\cite[Lemma~2.1]{KL22}) gives $C(X^{*k}) \ge L(X^{*k}) \ge 5k$.

Propositions~(prop:cx5), (prop:minimal), and~(prop:amplification) prove Theorem~(thm:main). Already at $k = 2$ ($n = 7$, $\Delta = 3$, $|V(G^{(2)})| = 20$) we have $C(\lk(I_7(G^{(2)}), A^{(2)})) = 10 > 9 = (7 - 1) \cdot 3 / 2$, showing that the failure of Conjecture~(conj:kimlew) is not a rounding artifact, and the gap $5k - \lfloor 9k / 2 \rfloor = \lceil k / 2 \rceil$ rules out any additive-constant repair.

## Verification and Acknowledgments

Large language models (Google Gemini and Anthropic Claude), computational search scripts, and the Lean proof assistant were used in developing, formally verifying, and preparing this note. The refutation of Conjecture~(conj:kimlew) (the counterexample construction and the lower bound $C(\lk(I_4(G), A)) \ge 5$ in Section~2) is machine-checked in Lean using only standard axioms; the formalization and verification scripts are archived at <https://doi.org/10.5281/zenodo.24918282> and <https://github.com/linh-math-proofs/kim-lew-1912-12605-c81>.

## References

- **[ABKK23]** R.~Aharoni, J.~Briggs, J.~Kim, and M.~Kim, *Rainbow independent sets in certain classes of graphs*, J. Graph Theory **104** (2023), no.~3, 557--584.

- **[Bjo95]** A.~Bj\"orner, *Topological methods*, in *Handbook of Combinatorics*, Vol.~2, R.~L. Graham, M.~Gr\"otschel, and L.~Lov\'asz (eds.), Elsevier (North-Holland), Amsterdam, 1995, pp.~1819--1872.

- **[BT09]** A.~Bj\"orner and M.~Tancer, *Note: Combinatorial Alexander duality---a short and elementary proof*, Discrete Comput. Geom. **42** (2009), no.~4, 586--593.

- **[KM05]** G.~Kalai and R.~Meshulam, *A topological colorful Helly theorem*, Adv. Math. **191** (2005), no.~2, 305--311.

- **[KL22]** M.~Kim and A.~Lew, *Complexes of graphs with bounded independence number*, Israel J. Math. **249** (2022), no.~1, 83--120; arXiv:1912.12605.

- **[Weg75]** G.~Wegner, *$d$-collapsing and nerves of families of convex sets*, Arch. Math. (Basel) **26** (1975), 317--321.
