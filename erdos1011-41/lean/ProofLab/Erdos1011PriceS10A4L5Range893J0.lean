import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range893J0Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 584))
def erdos1011PriceS10A4L5Range893J0Table : List Erdos1011PriceWitness := [
  ⟨893, 1, 4, 2, 44⟩,
  ⟨893, 4, 4, 2, 44⟩,
  ⟨893, 5, 4, 4, 70⟩,
  ⟨893, 8, 4, 4, 44⟩,
  ⟨893, 9, 4, 4, 70⟩,
  ⟨893, 16, 4, 4, 44⟩,
  ⟨893, 20, 4, 4, 70⟩,
  ⟨893, 32, 4, 4, 44⟩,
  ⟨893, 33, 4, 4, 70⟩,
  ⟨893, 36, 4, 4, 70⟩,
  ⟨893, 37, 4, 6, 90⟩,
  ⟨893, 40, 4, 6, 70⟩,
  ⟨893, 41, 4, 6, 90⟩,
  ⟨893, 48, 4, 6, 70⟩,
  ⟨893, 52, 4, 6, 90⟩,
  ⟨893, 64, 4, 4, 44⟩,
  ⟨893, 65, 4, 4, 70⟩,
  ⟨893, 68, 4, 4, 70⟩,
  ⟨893, 69, 4, 6, 90⟩,
  ⟨893, 72, 4, 6, 70⟩,
  ⟨893, 73, 4, 6, 90⟩,
  ⟨893, 80, 4, 6, 70⟩,
  ⟨893, 84, 4, 6, 90⟩,
  ⟨893, 96, 4, 6, 70⟩,
  ⟨893, 97, 4, 6, 90⟩,
  ⟨893, 100, 4, 6, 90⟩,
  ⟨893, 101, 4, 8, 104⟩,
  ⟨893, 104, 4, 8, 90⟩,
  ⟨893, 105, 3, 8, 102⟩,
  ⟨893, 112, 4, 8, 90⟩,
  ⟨893, 116, 3, 8, 102⟩,
  ⟨893, 256, 4, 4, 44⟩,
  ⟨893, 257, 4, 4, 70⟩,
  ⟨893, 260, 4, 4, 70⟩,
  ⟨893, 261, 4, 6, 90⟩,
  ⟨893, 264, 4, 6, 70⟩,
  ⟨893, 265, 4, 6, 90⟩,
  ⟨893, 272, 4, 6, 70⟩,
  ⟨893, 276, 4, 6, 90⟩,
  ⟨893, 288, 4, 6, 70⟩,
  ⟨893, 289, 4, 6, 90⟩,
  ⟨893, 292, 4, 6, 90⟩,
  ⟨893, 293, 4, 8, 104⟩,
  ⟨893, 296, 4, 8, 90⟩,
  ⟨893, 297, 3, 8, 102⟩,
  ⟨893, 304, 4, 8, 90⟩,
  ⟨893, 308, 3, 8, 102⟩,
  ⟨893, 320, 4, 6, 70⟩,
  ⟨893, 321, 4, 6, 90⟩,
  ⟨893, 324, 4, 6, 90⟩,
  ⟨893, 325, 4, 8, 104⟩,
  ⟨893, 328, 4, 8, 90⟩,
  ⟨893, 329, 3, 8, 102⟩,
  ⟨893, 336, 4, 8, 90⟩,
  ⟨893, 340, 3, 8, 102⟩,
  ⟨893, 352, 3, 8, 90⟩,
  ⟨893, 353, 3, 8, 100⟩,
  ⟨893, 356, 3, 8, 100⟩,
  ⟨893, 360, 3, 8, 94⟩,
  ⟨893, 368, 3, 8, 94⟩,
  ⟨893, 512, 4, 4, 44⟩,
  ⟨893, 513, 4, 4, 70⟩,
  ⟨893, 516, 4, 4, 70⟩,
  ⟨893, 517, 4, 6, 90⟩,
  ⟨893, 520, 4, 6, 70⟩,
  ⟨893, 521, 4, 6, 90⟩,
  ⟨893, 528, 4, 6, 70⟩,
  ⟨893, 532, 4, 6, 90⟩,
  ⟨893, 544, 4, 6, 70⟩,
  ⟨893, 545, 4, 6, 90⟩,
  ⟨893, 548, 4, 6, 90⟩,
  ⟨893, 549, 4, 8, 104⟩,
  ⟨893, 552, 4, 8, 90⟩,
  ⟨893, 553, 3, 8, 102⟩,
  ⟨893, 560, 4, 8, 90⟩,
  ⟨893, 564, 3, 8, 102⟩,
  ⟨893, 576, 4, 6, 70⟩,
  ⟨893, 577, 4, 6, 90⟩,
  ⟨893, 580, 4, 6, 90⟩,
  ⟨893, 581, 4, 8, 104⟩]

theorem erdos1011PriceS10A4L5Range893J0Keys : erdos1011PriceS10A4L5Range893J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range893J0Domain 893 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range893J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range893J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range893J0 {R J : Nat}
    (hR : 893 ≤ R ∧ R < 894) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 0 ≤ J ∧ J < 584)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range893J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range893J0Keys erdos1011PriceS10A4L5Range893J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range893J0
