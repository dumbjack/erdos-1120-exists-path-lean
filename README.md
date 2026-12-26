# Erdős Problem #1120 (`exists_path` Variant) in Lean 4

Lean 4 formalization of the Clunie–Netanyahu theorem for Erdős Problem #1120 (`Erdos1120.erdos_1120.variants.exists_path`), matching `FormalConjectures/ErdosProblems/1120.lean` in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures).

## Statement

Let $f \in \mathbb{C}[z]$ be a monic polynomial all of whose roots lie in the closed unit disk $\{z \in \mathbb{C} : |z| \le 1\}$. Then there exists $w \in \mathbb{C}$ with $|w| = 1$ and a continuous path $\gamma : [0, 1] \to \mathbb{C}$ from $0$ to $w$ such that $|f(\gamma(t))| \le 1$ for all $t \in [0, 1]$.

```lean
theorem Erdos1120.erdos_1120.variants.exists_path (f : ℂ[X]) (hf : f.Monic)
    (hroots : f.rootSet ℂ ⊆ Metric.closedBall 0 1) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ ∃ γ : Path (0 : ℂ) w, Set.range γ ⊆ {z | ‖f.eval z‖ ≤ 1}
```

This establishes path existence only. The question about the growth of the shortest path length remains separate.

## Proof Outline

1. **Reflected polynomial majorant.** Factor $f(z) = \prod_{j=1}^n (z - a_j)$ over $\mathbb{C}$ with $|a_j| \le 1$, and define
   $$g(z) = \prod_{j=1}^n (1 - \overline{a_j} z).$$
   The identity $|1 - \overline{a} z|^2 - |z - a|^2 = (1 - |z|^2)(1 - |a|^2) \ge 0$ shows $|f(z)| \le |g(z)|$ on the closed unit disk, while $g(0) = 1$ and $g(z) \ne 0$ for all $|z| < 1$.
2. **Exit segment from the origin.** If $g = 1$, the radial segment $[0, 1]$ suffices. Otherwise $g(z) - 1 = z^k q(z)$ with $k \ge 1$ and $q(0) = c \ne 0$; choosing a unit direction $u$ with $u^k c = -|c|$ yields a short segment $[0, z_1]$ in $\{|z| < 1, |g(z)| \le 1\}$ with $|g(z_1)| < 1$.
3. **Maximum modulus principle on the sublevel component.** Let $C$ be the connected component of $z_1$ in $U = \{|z| < 1, |g(z)| < 1\}$. Since $C$ is connected and open in $\mathbb{C}$, it is path-connected. If $|g(w)| \ge 1$ held at every $w \in \overline{C} \cap \{|z| = 1\}$, then $|g| \ge 1$ on $\partial C$ and $g$ would be nonvanishing on $\overline{C}$; applying the maximum modulus principle to $1/g$ on $C$ would give $|g(z_1)| \ge 1$, a contradiction.
4. **Path assembly.** Picking $w \in \overline{C}$ with $|w| = 1$ and $|g(w)| < 1$, an open ball $B(w, \delta) \subseteq \{|g| < 1\}$ meets $C$ at some $z_2 \in C$. Concatenating the segment $[0, z_1]$, a path from $z_1$ to $z_2$ inside $C$, and the segment $[z_2, w]$ yields a path from $0$ to $w$ inside $\{|z| \le 1, |g(z)| \le 1\} \subseteq \{|f(z)| \le 1\}$.

## Verification

- **Toolchain:** `leanprover/lean4:v4.36.0`
- **Mathlib:** `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Build:** `lake build Challenge Solution` (`Solution.lean`: 389 lines, 0 errors, 0 warnings, 0 `sorry`)
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound`
- **Signature parity:** `set_option pp.all true` check confirms exact agreement between `Challenge.lean` and `Solution.lean`.

## References & Attribution

- J. Clunie and E. Netanyahu (personal communication), reported in W. K. Hayman, *Research problems in function theory: new problems*, Proceedings of the Symposium on Complex Analysis (Canterbury, 1973), London Math. Soc. Lecture Note Ser. 12 (1974), pp. 155–180.
- [Erdős Problems #1120](https://www.erdosproblems.com/1120).
- [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1120.lean) (`FormalConjectures/ErdosProblems/1120.lean`).

## Contributions and license

- **Project lead:** 洪浩淼 (Hong Haomiao)
- **License:** Apache-2.0

Hong Haomiao directed the project and maintains the repository. Gemini Neon generated and debugged the Lean proofs. Codex reviewed the metadata, recompiled the Lean files and checked the target signatures and axioms. The intentional placeholders in `Challenge.lean` specify the comparison targets.
