import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range1007J0Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 513))
def erdos1011PriceS10A4L7Range1007J0Table : List Erdos1011PriceWitness := [
  ⟨1007, 1, 3, 3, 34⟩,
  ⟨1007, 2, 3, 3, 34⟩,
  ⟨1007, 4, 3, 3, 34⟩,
  ⟨1007, 5, 3, 5, 58⟩,
  ⟨1007, 8, 3, 1, 33⟩,
  ⟨1007, 9, 3, 3, 56⟩,
  ⟨1007, 10, 3, 3, 56⟩,
  ⟨1007, 32, 3, 1, 33⟩,
  ⟨1007, 33, 3, 3, 56⟩,
  ⟨1007, 34, 3, 3, 56⟩,
  ⟨1007, 36, 3, 3, 56⟩,
  ⟨1007, 37, 3, 5, 76⟩,
  ⟨1007, 40, 3, 3, 56⟩,
  ⟨1007, 41, 3, 5, 76⟩,
  ⟨1007, 42, 3, 5, 76⟩,
  ⟨1007, 64, 3, 3, 34⟩,
  ⟨1007, 66, 3, 5, 58⟩,
  ⟨1007, 68, 3, 5, 58⟩,
  ⟨1007, 72, 3, 3, 56⟩,
  ⟨1007, 74, 3, 5, 76⟩,
  ⟨1007, 128, 3, 3, 34⟩,
  ⟨1007, 129, 3, 5, 58⟩,
  ⟨1007, 130, 3, 5, 58⟩,
  ⟨1007, 132, 3, 5, 58⟩,
  ⟨1007, 133, 3, 6, 78⟩,
  ⟨1007, 136, 3, 3, 56⟩,
  ⟨1007, 137, 3, 5, 76⟩,
  ⟨1007, 138, 3, 5, 76⟩,
  ⟨1007, 160, 3, 3, 56⟩,
  ⟨1007, 161, 3, 5, 76⟩,
  ⟨1007, 162, 3, 5, 76⟩,
  ⟨1007, 164, 3, 5, 76⟩,
  ⟨1007, 165, 3, 6, 92⟩,
  ⟨1007, 168, 3, 5, 76⟩,
  ⟨1007, 169, 3, 6, 91⟩,
  ⟨1007, 170, 3, 6, 91⟩,
  ⟨1007, 192, 3, 5, 58⟩,
  ⟨1007, 194, 3, 6, 78⟩,
  ⟨1007, 196, 2, 6, 78⟩,
  ⟨1007, 200, 3, 5, 76⟩,
  ⟨1007, 202, 3, 6, 92⟩,
  ⟨1007, 256, 3, 3, 34⟩,
  ⟨1007, 257, 3, 5, 58⟩,
  ⟨1007, 258, 3, 5, 58⟩,
  ⟨1007, 260, 3, 5, 58⟩,
  ⟨1007, 261, 3, 6, 78⟩,
  ⟨1007, 264, 3, 3, 56⟩,
  ⟨1007, 265, 3, 5, 76⟩,
  ⟨1007, 266, 3, 5, 76⟩,
  ⟨1007, 288, 3, 3, 56⟩,
  ⟨1007, 289, 3, 5, 76⟩,
  ⟨1007, 290, 3, 5, 76⟩,
  ⟨1007, 292, 3, 5, 76⟩,
  ⟨1007, 293, 3, 6, 92⟩,
  ⟨1007, 296, 3, 5, 76⟩,
  ⟨1007, 297, 3, 6, 91⟩,
  ⟨1007, 298, 3, 6, 91⟩,
  ⟨1007, 320, 3, 5, 58⟩,
  ⟨1007, 322, 3, 6, 78⟩,
  ⟨1007, 324, 2, 6, 78⟩,
  ⟨1007, 328, 3, 5, 76⟩,
  ⟨1007, 330, 3, 6, 92⟩,
  ⟨1007, 384, 3, 5, 58⟩,
  ⟨1007, 385, 2, 6, 78⟩,
  ⟨1007, 386, 2, 6, 78⟩,
  ⟨1007, 388, 2, 6, 74⟩,
  ⟨1007, 389, 2, 8, 86⟩,
  ⟨1007, 392, 3, 5, 76⟩,
  ⟨1007, 393, 2, 6, 90⟩,
  ⟨1007, 394, 2, 6, 90⟩,
  ⟨1007, 416, 3, 5, 76⟩,
  ⟨1007, 417, 2, 6, 90⟩,
  ⟨1007, 418, 2, 6, 90⟩,
  ⟨1007, 420, 2, 6, 86⟩,
  ⟨1007, 424, 3, 6, 91⟩,
  ⟨1007, 448, 2, 6, 74⟩,
  ⟨1007, 450, 2, 8, 86⟩,
  ⟨1007, 452, 2, 8, 82⟩,
  ⟨1007, 456, 2, 6, 86⟩,
  ⟨1007, 512, 3, 3, 34⟩]

theorem erdos1011PriceS10A4L7Range1007J0Keys : erdos1011PriceS10A4L7Range1007J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range1007J0Domain 1007 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range1007J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range1007J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range1007J0 {R J : Nat}
    (hR : 1007 ≤ R ∧ R < 1008) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hJrange : 0 ≤ J ∧ J < 513)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L7Range1007J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range1007J0Keys erdos1011PriceS10A4L7Range1007J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range1007J0
