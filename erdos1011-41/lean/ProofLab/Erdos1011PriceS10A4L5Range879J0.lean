import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range879J0Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 581))
def erdos1011PriceS10A4L5Range879J0Table : List Erdos1011PriceWitness := [
  ⟨879, 1, 4, 2, 44⟩,
  ⟨879, 2, 4, 4, 44⟩,
  ⟨879, 4, 4, 4, 44⟩,
  ⟨879, 5, 4, 4, 70⟩,
  ⟨879, 8, 4, 2, 44⟩,
  ⟨879, 9, 4, 4, 70⟩,
  ⟨879, 10, 4, 4, 70⟩,
  ⟨879, 32, 4, 4, 44⟩,
  ⟨879, 33, 4, 4, 70⟩,
  ⟨879, 34, 4, 6, 70⟩,
  ⟨879, 36, 4, 6, 70⟩,
  ⟨879, 37, 4, 6, 90⟩,
  ⟨879, 40, 4, 4, 70⟩,
  ⟨879, 41, 4, 6, 90⟩,
  ⟨879, 42, 4, 6, 90⟩,
  ⟨879, 64, 4, 4, 44⟩,
  ⟨879, 65, 4, 4, 70⟩,
  ⟨879, 66, 4, 6, 70⟩,
  ⟨879, 68, 4, 6, 70⟩,
  ⟨879, 69, 4, 6, 90⟩,
  ⟨879, 72, 4, 4, 70⟩,
  ⟨879, 73, 4, 6, 90⟩,
  ⟨879, 74, 4, 6, 90⟩,
  ⟨879, 96, 4, 6, 70⟩,
  ⟨879, 97, 4, 6, 90⟩,
  ⟨879, 98, 4, 8, 90⟩,
  ⟨879, 100, 4, 8, 90⟩,
  ⟨879, 101, 3, 8, 102⟩,
  ⟨879, 104, 4, 6, 90⟩,
  ⟨879, 105, 4, 8, 104⟩,
  ⟨879, 106, 3, 8, 102⟩,
  ⟨879, 256, 4, 4, 44⟩,
  ⟨879, 257, 4, 4, 70⟩,
  ⟨879, 258, 4, 6, 70⟩,
  ⟨879, 260, 4, 6, 70⟩,
  ⟨879, 261, 4, 6, 90⟩,
  ⟨879, 264, 4, 4, 70⟩,
  ⟨879, 265, 4, 6, 90⟩,
  ⟨879, 266, 4, 6, 90⟩,
  ⟨879, 288, 4, 6, 70⟩,
  ⟨879, 289, 4, 6, 90⟩,
  ⟨879, 290, 4, 8, 90⟩,
  ⟨879, 292, 4, 8, 90⟩,
  ⟨879, 293, 3, 8, 102⟩,
  ⟨879, 296, 4, 6, 90⟩,
  ⟨879, 297, 4, 8, 104⟩,
  ⟨879, 298, 3, 8, 102⟩,
  ⟨879, 320, 4, 6, 70⟩,
  ⟨879, 321, 4, 6, 90⟩,
  ⟨879, 322, 4, 8, 90⟩,
  ⟨879, 324, 4, 8, 90⟩,
  ⟨879, 325, 3, 8, 102⟩,
  ⟨879, 328, 4, 6, 90⟩,
  ⟨879, 329, 4, 8, 104⟩,
  ⟨879, 330, 3, 8, 102⟩,
  ⟨879, 352, 3, 8, 90⟩,
  ⟨879, 353, 3, 8, 100⟩,
  ⟨879, 354, 3, 8, 94⟩,
  ⟨879, 356, 3, 8, 94⟩,
  ⟨879, 360, 3, 8, 100⟩,
  ⟨879, 512, 4, 4, 44⟩,
  ⟨879, 513, 4, 4, 70⟩,
  ⟨879, 514, 4, 6, 70⟩,
  ⟨879, 516, 4, 6, 70⟩,
  ⟨879, 517, 4, 6, 90⟩,
  ⟨879, 520, 4, 4, 70⟩,
  ⟨879, 521, 4, 6, 90⟩,
  ⟨879, 522, 4, 6, 90⟩,
  ⟨879, 544, 4, 6, 70⟩,
  ⟨879, 545, 4, 6, 90⟩,
  ⟨879, 546, 4, 8, 90⟩,
  ⟨879, 548, 4, 8, 90⟩,
  ⟨879, 549, 3, 8, 102⟩,
  ⟨879, 552, 4, 6, 90⟩,
  ⟨879, 553, 4, 8, 104⟩,
  ⟨879, 554, 3, 8, 102⟩,
  ⟨879, 576, 4, 6, 70⟩,
  ⟨879, 577, 4, 6, 90⟩,
  ⟨879, 578, 4, 8, 90⟩,
  ⟨879, 580, 4, 8, 90⟩]

theorem erdos1011PriceS10A4L5Range879J0Keys : erdos1011PriceS10A4L5Range879J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range879J0Domain 879 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range879J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range879J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range879J0 {R J : Nat}
    (hR : 879 ≤ R ∧ R < 880) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 0 ≤ J ∧ J < 581)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range879J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range879J0Keys erdos1011PriceS10A4L5Range879J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range879J0
