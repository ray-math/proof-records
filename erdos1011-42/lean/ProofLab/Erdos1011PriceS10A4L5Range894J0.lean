import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range894J0Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 586))
def erdos1011PriceS10A4L5Range894J0Table : List Erdos1011PriceWitness := [
  ⟨894, 2, 4, 2, 44⟩,
  ⟨894, 4, 4, 4, 44⟩,
  ⟨894, 8, 4, 4, 44⟩,
  ⟨894, 10, 4, 4, 70⟩,
  ⟨894, 16, 4, 2, 44⟩,
  ⟨894, 18, 4, 4, 70⟩,
  ⟨894, 20, 4, 4, 70⟩,
  ⟨894, 32, 4, 4, 44⟩,
  ⟨894, 34, 4, 4, 70⟩,
  ⟨894, 36, 4, 6, 70⟩,
  ⟨894, 40, 4, 6, 70⟩,
  ⟨894, 42, 4, 6, 90⟩,
  ⟨894, 48, 4, 4, 70⟩,
  ⟨894, 50, 4, 6, 90⟩,
  ⟨894, 52, 4, 6, 90⟩,
  ⟨894, 64, 4, 4, 44⟩,
  ⟨894, 66, 4, 4, 70⟩,
  ⟨894, 68, 4, 6, 70⟩,
  ⟨894, 72, 4, 6, 70⟩,
  ⟨894, 74, 4, 6, 90⟩,
  ⟨894, 80, 4, 4, 70⟩,
  ⟨894, 82, 4, 6, 90⟩,
  ⟨894, 84, 4, 6, 90⟩,
  ⟨894, 96, 4, 6, 70⟩,
  ⟨894, 98, 4, 6, 90⟩,
  ⟨894, 100, 4, 8, 90⟩,
  ⟨894, 104, 4, 8, 90⟩,
  ⟨894, 106, 3, 8, 102⟩,
  ⟨894, 112, 4, 6, 90⟩,
  ⟨894, 114, 4, 8, 104⟩,
  ⟨894, 116, 3, 8, 102⟩,
  ⟨894, 256, 4, 4, 44⟩,
  ⟨894, 258, 4, 4, 70⟩,
  ⟨894, 260, 4, 6, 70⟩,
  ⟨894, 264, 4, 6, 70⟩,
  ⟨894, 266, 4, 6, 90⟩,
  ⟨894, 272, 4, 4, 70⟩,
  ⟨894, 274, 4, 6, 90⟩,
  ⟨894, 276, 4, 6, 90⟩,
  ⟨894, 288, 4, 6, 70⟩,
  ⟨894, 290, 4, 6, 90⟩,
  ⟨894, 292, 4, 8, 90⟩,
  ⟨894, 296, 4, 8, 90⟩,
  ⟨894, 298, 3, 8, 102⟩,
  ⟨894, 304, 4, 6, 90⟩,
  ⟨894, 306, 4, 8, 104⟩,
  ⟨894, 308, 3, 8, 102⟩,
  ⟨894, 320, 4, 6, 70⟩,
  ⟨894, 322, 4, 6, 90⟩,
  ⟨894, 324, 4, 8, 90⟩,
  ⟨894, 328, 4, 8, 90⟩,
  ⟨894, 330, 3, 8, 102⟩,
  ⟨894, 336, 4, 6, 90⟩,
  ⟨894, 338, 4, 8, 104⟩,
  ⟨894, 340, 3, 8, 102⟩,
  ⟨894, 352, 3, 8, 90⟩,
  ⟨894, 354, 3, 8, 100⟩,
  ⟨894, 356, 3, 8, 94⟩,
  ⟨894, 360, 3, 8, 94⟩,
  ⟨894, 368, 3, 8, 100⟩,
  ⟨894, 512, 4, 4, 44⟩,
  ⟨894, 514, 4, 4, 70⟩,
  ⟨894, 516, 4, 6, 70⟩,
  ⟨894, 520, 4, 6, 70⟩,
  ⟨894, 522, 4, 6, 90⟩,
  ⟨894, 528, 4, 4, 70⟩,
  ⟨894, 530, 4, 6, 90⟩,
  ⟨894, 532, 4, 6, 90⟩,
  ⟨894, 544, 4, 6, 70⟩,
  ⟨894, 546, 4, 6, 90⟩,
  ⟨894, 548, 4, 8, 90⟩,
  ⟨894, 552, 4, 8, 90⟩,
  ⟨894, 554, 3, 8, 102⟩,
  ⟨894, 560, 4, 6, 90⟩,
  ⟨894, 562, 4, 8, 104⟩,
  ⟨894, 564, 3, 8, 102⟩,
  ⟨894, 576, 4, 6, 70⟩,
  ⟨894, 578, 4, 6, 90⟩,
  ⟨894, 580, 4, 8, 90⟩,
  ⟨894, 584, 4, 8, 90⟩]

theorem erdos1011PriceS10A4L5Range894J0Keys : erdos1011PriceS10A4L5Range894J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range894J0Domain 894 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range894J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range894J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range894J0 {R J : Nat}
    (hR : 894 ≤ R ∧ R < 895) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 0 ≤ J ∧ J < 586)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range894J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range894J0Keys erdos1011PriceS10A4L5Range894J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range894J0
