/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.LinearAlgebra.Orientation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Oriented.Affine
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-!
# Erdős Problem 189, parallelogram variant: the positive answer

Erdős Problem 189 ([erdosproblems.com/189](https://www.erdosproblems.com/189)) asks whether, for
every finite colouring of the plane, some colour class contains the vertices of a rectangle of
every area. Kovač ([arXiv:2309.09973](https://arxiv.org/abs/2309.09973)) showed that the answer
for rectangles is no, and lists the same question for parallelograms, due to Erdős and Graham, as
open (Problem 6 there).

At the commit named below, google-deepmind/formal-conjectures states the parallelogram variant as
`Erdos189.erdos_189.variants.parallelogram : ¬ Erdos189For P A`, tagged `research open`, where `P`
says that the opposite sides `ab, cd` and `ad, bc` lie on parallel lines and `A a b c d` is
`dist a b * dist b c * sin (∡ a b c)`.

The theorem `E189.positive` below states the positive answer, `Erdos189For P A` (without `¬`), for
the same `P` and the same area function: for every `n > 0` and every colouring `ℝ² → Fin n` there
is one colour such that, for every real `area > 0`, that colour class contains four points
`a, b, c, d` with

* `IsCcwConvexPolygon ![a, b, c, d]`: for any three of the four points, taken in the order
  `a, b, c, d`, the oriented angle at the middle one has sign `1`, so `abcd` is a strictly convex
  quadrilateral with no three vertices collinear. Here `∡ a b c` is the angle at `b` from
  `a -ᵥ b` to `c -ᵥ b`, so, with the standard orientation of `ℝ²`, sign `1` means that
  `a, b, c, d` run clockwise. The name "Ccw" and the docstring of the copied definition below
  come from formal-conjectures;
* `line[ℝ, a, b] ∥ line[ℝ, c, d]` and `line[ℝ, a, d] ∥ line[ℝ, b, c]`: opposite sides lie on
  parallel lines, so `abcd` is a non-degenerate parallelogram;
* `dist a b * dist b c * (∡ a b c).sin = area`: the area of that parallelogram is `area`
  (`∡ a b c` is the oriented angle at `b`, whose sine is positive here).

The colouring is arbitrary: no measurability or regularity is assumed. The theorem is the
negation of that formal-conjectures statement.

## Provenance of the definitions

The notation `ℝ²`, the instances `Module.orientedEuclideanSpaceFinTwo` and
`fact_finrank_euclideanSpace_fin_two`, and the definitions `EuclideanGeometry.IsCcwConvexPolygon`
and `Erdos189.Erdos189For` are copied verbatim from google-deepmind/formal-conjectures at commit
`a61ab09632df039ef8381b6ac8accc5ce4d954d7` (files
`FormalConjecturesForMathlib/Geometry/2d.lean` and `FormalConjectures/ErdosProblems/189.lean`,
copyright 2025 The Formal Conjectures Authors, Apache-2.0); the docstring of `Erdos189For` is
extended below. The two instances give `ℝ²` the orientation of its standard basis and record that
it has dimension 2; the oriented angle `∡` needs both. Everything else is Mathlib.
-/

@[expose] public section

scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open scoped EuclideanGeometry Finset

/-- Oriented angles make sense in 2d.

Note: this can't blindly be added to mathlib as it creates an "instance diamond"
with an instance for modules satisfying `is_empty`. -/
noncomputable instance Module.orientedEuclideanSpaceFinTwo : Module.Oriented ℝ ℝ² (Fin 2) :=
  ⟨Basis.orientation <| PiLp.basisFun 2 _ _⟩

/-- Two dimensional euclidean space is two-dimensional. -/
instance fact_finrank_euclideanSpace_fin_two : Fact (Module.finrank ℝ ℝ² = 2) :=
  ⟨finrank_euclideanSpace_fin⟩

namespace EuclideanGeometry

variable {V P : Type*} {n : ℕ}

variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]

variable [Module.Oriented ℝ V (Fin 2)] [Fact (Module.finrank ℝ V = 2)] {p : Fin n → P}

/-- The statement that a sequence of points form a counter-clockwise convex polygon. -/
def IsCcwConvexPolygon (p : Fin n → P) : Prop :=
  ∀ ⦃i j k⦄, i < j → j < k → (∡ (p i) (p j) (p k)).sign = 1

end EuclideanGeometry

open Affine EuclideanGeometry

namespace Erdos189

/-- Erdős problem 189 asked whether the below holds for all rectangles.

`Erdos189For P A` says: for every `n > 0` and every colouring of `ℝ²` with `n` colours, there is a
colour such that for every real `area > 0` there are four points `a, b, c, d` of that colour with
`IsCcwConvexPolygon ![a, b, c, d]`, `A a b c d = area` and `P a b c d`. -/
def Erdos189For (P : ℝ² → ℝ² → ℝ² → ℝ² → Prop) (A : ℝ² → ℝ² → ℝ² → ℝ² → ℝ) :=
    ∀ᵉ (n > 0) (colouring : ℝ² → Fin n), ∃ colour, ∀ area > (0 : ℝ), ∃ a b c d,
      {a, b, c, d} ⊆ colouring⁻¹' {colour} ∧
      IsCcwConvexPolygon ![a, b, c, d] ∧
      A a b c d = area ∧
      P a b c d

end Erdos189

namespace E189

/-- **Positive answer to the parallelogram variant of Erdős Problem 189.** For every finite
colouring of the plane, some colour class contains the vertices of a strictly convex
parallelogram `abcd` (vertices in clockwise order) of every positive area, the area being
`dist a b * dist b c * sin (∡ a b c)`. This is `Erdos189For` for the parallelogram predicate and
area function of `Erdos189.erdos_189.variants.parallelogram` in formal-conjectures, without the
`¬` of that statement. -/
theorem positive : Erdos189.Erdos189For
    (fun a b c d ↦ line[ℝ,a,b] ∥ line[ℝ,c,d] ∧ line[ℝ,a,d] ∥ line[ℝ,b,c])
    (fun a b c _ ↦ dist a b * dist b c * (∡ a b c).sin) := by
  sorry

end E189
