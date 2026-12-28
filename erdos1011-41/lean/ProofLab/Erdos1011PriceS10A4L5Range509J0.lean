import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range509J0Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 328))
def erdos1011PriceS10A4L5Range509J0Table : List Erdos1011PriceWitness := [
  ⟨509, 1, 4, 2, 44⟩,
  ⟨509, 4, 4, 2, 44⟩,
  ⟨509, 5, 4, 4, 70⟩,
  ⟨509, 8, 4, 4, 44⟩,
  ⟨509, 9, 4, 4, 70⟩,
  ⟨509, 16, 4, 4, 44⟩,
  ⟨509, 20, 4, 4, 70⟩,
  ⟨509, 32, 4, 4, 44⟩,
  ⟨509, 33, 4, 4, 70⟩,
  ⟨509, 36, 4, 4, 70⟩,
  ⟨509, 37, 4, 6, 90⟩,
  ⟨509, 40, 4, 6, 70⟩,
  ⟨509, 41, 4, 6, 90⟩,
  ⟨509, 48, 4, 6, 70⟩,
  ⟨509, 52, 4, 6, 90⟩,
  ⟨509, 64, 4, 4, 44⟩,
  ⟨509, 65, 4, 4, 70⟩,
  ⟨509, 68, 4, 4, 70⟩,
  ⟨509, 69, 4, 6, 90⟩,
  ⟨509, 72, 4, 6, 70⟩,
  ⟨509, 73, 4, 6, 90⟩,
  ⟨509, 80, 4, 6, 70⟩,
  ⟨509, 84, 4, 6, 90⟩,
  ⟨509, 96, 4, 6, 70⟩,
  ⟨509, 97, 4, 6, 90⟩,
  ⟨509, 100, 4, 6, 90⟩,
  ⟨509, 101, 4, 8, 104⟩,
  ⟨509, 104, 4, 8, 90⟩,
  ⟨509, 105, 3, 8, 102⟩,
  ⟨509, 112, 4, 8, 90⟩,
  ⟨509, 116, 3, 8, 102⟩,
  ⟨509, 128, 4, 4, 44⟩,
  ⟨509, 129, 4, 4, 70⟩,
  ⟨509, 132, 4, 4, 70⟩,
  ⟨509, 133, 4, 6, 90⟩,
  ⟨509, 136, 4, 6, 70⟩,
  ⟨509, 137, 4, 6, 90⟩,
  ⟨509, 144, 4, 6, 70⟩,
  ⟨509, 148, 4, 6, 90⟩,
  ⟨509, 160, 4, 6, 70⟩,
  ⟨509, 161, 4, 6, 90⟩,
  ⟨509, 164, 4, 6, 90⟩,
  ⟨509, 165, 4, 8, 104⟩,
  ⟨509, 168, 4, 8, 90⟩,
  ⟨509, 169, 3, 8, 102⟩,
  ⟨509, 176, 4, 8, 90⟩,
  ⟨509, 180, 3, 8, 102⟩,
  ⟨509, 192, 4, 6, 70⟩,
  ⟨509, 193, 4, 6, 90⟩,
  ⟨509, 196, 4, 6, 90⟩,
  ⟨509, 197, 4, 8, 104⟩,
  ⟨509, 200, 4, 8, 90⟩,
  ⟨509, 201, 3, 8, 102⟩,
  ⟨509, 208, 4, 8, 90⟩,
  ⟨509, 212, 3, 8, 102⟩,
  ⟨509, 224, 3, 8, 90⟩,
  ⟨509, 225, 3, 8, 100⟩,
  ⟨509, 228, 3, 8, 100⟩,
  ⟨509, 232, 3, 8, 94⟩,
  ⟨509, 240, 3, 8, 94⟩,
  ⟨509, 256, 4, 4, 44⟩,
  ⟨509, 257, 4, 4, 70⟩,
  ⟨509, 260, 4, 4, 70⟩,
  ⟨509, 261, 4, 6, 90⟩,
  ⟨509, 264, 4, 6, 70⟩,
  ⟨509, 265, 4, 6, 90⟩,
  ⟨509, 272, 4, 6, 70⟩,
  ⟨509, 276, 4, 6, 90⟩,
  ⟨509, 288, 4, 6, 70⟩,
  ⟨509, 289, 4, 6, 90⟩,
  ⟨509, 292, 4, 6, 90⟩,
  ⟨509, 293, 4, 8, 104⟩,
  ⟨509, 296, 4, 8, 90⟩,
  ⟨509, 297, 3, 8, 102⟩,
  ⟨509, 304, 4, 8, 90⟩,
  ⟨509, 308, 3, 8, 102⟩,
  ⟨509, 320, 4, 6, 70⟩,
  ⟨509, 321, 4, 6, 90⟩,
  ⟨509, 324, 4, 6, 90⟩,
  ⟨509, 325, 4, 8, 104⟩]

theorem erdos1011PriceS10A4L5Range509J0Keys : erdos1011PriceS10A4L5Range509J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range509J0Domain 509 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range509J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range509J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range509J0 {R J : Nat}
    (hR : 509 ≤ R ∧ R < 510) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 0 ≤ J ∧ J < 328)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range509J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range509J0Keys erdos1011PriceS10A4L5Range509J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range509J0
