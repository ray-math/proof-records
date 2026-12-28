import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range495J0Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 325))
def erdos1011PriceS10A4L5Range495J0Table : List Erdos1011PriceWitness := [
  ⟨495, 1, 4, 2, 44⟩,
  ⟨495, 2, 4, 4, 44⟩,
  ⟨495, 4, 4, 4, 44⟩,
  ⟨495, 5, 4, 4, 70⟩,
  ⟨495, 8, 4, 2, 44⟩,
  ⟨495, 9, 4, 4, 70⟩,
  ⟨495, 10, 4, 4, 70⟩,
  ⟨495, 32, 4, 4, 44⟩,
  ⟨495, 33, 4, 4, 70⟩,
  ⟨495, 34, 4, 6, 70⟩,
  ⟨495, 36, 4, 6, 70⟩,
  ⟨495, 37, 4, 6, 90⟩,
  ⟨495, 40, 4, 4, 70⟩,
  ⟨495, 41, 4, 6, 90⟩,
  ⟨495, 42, 4, 6, 90⟩,
  ⟨495, 64, 4, 4, 44⟩,
  ⟨495, 65, 4, 4, 70⟩,
  ⟨495, 66, 4, 6, 70⟩,
  ⟨495, 68, 4, 6, 70⟩,
  ⟨495, 69, 4, 6, 90⟩,
  ⟨495, 72, 4, 4, 70⟩,
  ⟨495, 73, 4, 6, 90⟩,
  ⟨495, 74, 4, 6, 90⟩,
  ⟨495, 96, 4, 6, 70⟩,
  ⟨495, 97, 4, 6, 90⟩,
  ⟨495, 98, 4, 8, 90⟩,
  ⟨495, 100, 4, 8, 90⟩,
  ⟨495, 101, 3, 8, 102⟩,
  ⟨495, 104, 4, 6, 90⟩,
  ⟨495, 105, 4, 8, 104⟩,
  ⟨495, 106, 3, 8, 102⟩,
  ⟨495, 128, 4, 4, 44⟩,
  ⟨495, 129, 4, 4, 70⟩,
  ⟨495, 130, 4, 6, 70⟩,
  ⟨495, 132, 4, 6, 70⟩,
  ⟨495, 133, 4, 6, 90⟩,
  ⟨495, 136, 4, 4, 70⟩,
  ⟨495, 137, 4, 6, 90⟩,
  ⟨495, 138, 4, 6, 90⟩,
  ⟨495, 160, 4, 6, 70⟩,
  ⟨495, 161, 4, 6, 90⟩,
  ⟨495, 162, 4, 8, 90⟩,
  ⟨495, 164, 4, 8, 90⟩,
  ⟨495, 165, 3, 8, 102⟩,
  ⟨495, 168, 4, 6, 90⟩,
  ⟨495, 169, 4, 8, 104⟩,
  ⟨495, 170, 3, 8, 102⟩,
  ⟨495, 192, 4, 6, 70⟩,
  ⟨495, 193, 4, 6, 90⟩,
  ⟨495, 194, 4, 8, 90⟩,
  ⟨495, 196, 4, 8, 90⟩,
  ⟨495, 197, 3, 8, 102⟩,
  ⟨495, 200, 4, 6, 90⟩,
  ⟨495, 201, 4, 8, 104⟩,
  ⟨495, 202, 3, 8, 102⟩,
  ⟨495, 224, 3, 8, 90⟩,
  ⟨495, 225, 3, 8, 100⟩,
  ⟨495, 226, 3, 8, 94⟩,
  ⟨495, 228, 3, 8, 94⟩,
  ⟨495, 232, 3, 8, 100⟩,
  ⟨495, 256, 4, 4, 44⟩,
  ⟨495, 257, 4, 4, 70⟩,
  ⟨495, 258, 4, 6, 70⟩,
  ⟨495, 260, 4, 6, 70⟩,
  ⟨495, 261, 4, 6, 90⟩,
  ⟨495, 264, 4, 4, 70⟩,
  ⟨495, 265, 4, 6, 90⟩,
  ⟨495, 266, 4, 6, 90⟩,
  ⟨495, 288, 4, 6, 70⟩,
  ⟨495, 289, 4, 6, 90⟩,
  ⟨495, 290, 4, 8, 90⟩,
  ⟨495, 292, 4, 8, 90⟩,
  ⟨495, 293, 3, 8, 102⟩,
  ⟨495, 296, 4, 6, 90⟩,
  ⟨495, 297, 4, 8, 104⟩,
  ⟨495, 298, 3, 8, 102⟩,
  ⟨495, 320, 4, 6, 70⟩,
  ⟨495, 321, 4, 6, 90⟩,
  ⟨495, 322, 4, 8, 90⟩,
  ⟨495, 324, 4, 8, 90⟩]

theorem erdos1011PriceS10A4L5Range495J0Keys : erdos1011PriceS10A4L5Range495J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range495J0Domain 495 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range495J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range495J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range495J0 {R J : Nat}
    (hR : 495 ≤ R ∧ R < 496) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 0 ≤ J ∧ J < 325)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range495J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range495J0Keys erdos1011PriceS10A4L5Range495J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range495J0
