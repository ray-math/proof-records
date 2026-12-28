import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range759Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range759Table : List Erdos1011PriceWitness := [
  ⟨759, 1, 4, 4, 44⟩,
  ⟨759, 2, 4, 4, 44⟩,
  ⟨759, 4, 4, 2, 44⟩,
  ⟨759, 5, 4, 4, 70⟩,
  ⟨759, 16, 4, 2, 44⟩,
  ⟨759, 17, 4, 4, 70⟩,
  ⟨759, 18, 4, 4, 70⟩,
  ⟨759, 20, 4, 4, 70⟩,
  ⟨759, 21, 4, 6, 90⟩,
  ⟨759, 32, 4, 4, 44⟩,
  ⟨759, 33, 4, 6, 70⟩,
  ⟨759, 34, 4, 6, 70⟩,
  ⟨759, 36, 4, 4, 70⟩,
  ⟨759, 37, 4, 6, 90⟩,
  ⟨759, 64, 4, 4, 44⟩,
  ⟨759, 66, 4, 6, 70⟩,
  ⟨759, 68, 4, 4, 70⟩,
  ⟨759, 80, 4, 4, 70⟩,
  ⟨759, 82, 4, 6, 90⟩,
  ⟨759, 84, 4, 6, 90⟩,
  ⟨759, 128, 4, 4, 44⟩,
  ⟨759, 129, 4, 6, 70⟩,
  ⟨759, 130, 4, 6, 70⟩,
  ⟨759, 132, 4, 4, 70⟩,
  ⟨759, 133, 4, 6, 90⟩,
  ⟨759, 144, 4, 4, 70⟩,
  ⟨759, 145, 4, 6, 90⟩,
  ⟨759, 146, 4, 6, 90⟩,
  ⟨759, 148, 4, 6, 90⟩,
  ⟨759, 149, 4, 8, 104⟩,
  ⟨759, 160, 4, 6, 70⟩,
  ⟨759, 161, 4, 8, 90⟩,
  ⟨759, 162, 3, 8, 90⟩,
  ⟨759, 164, 4, 6, 90⟩,
  ⟨759, 165, 3, 8, 102⟩,
  ⟨759, 192, 4, 6, 70⟩,
  ⟨759, 194, 4, 8, 90⟩,
  ⟨759, 196, 4, 6, 90⟩,
  ⟨759, 208, 4, 6, 90⟩,
  ⟨759, 210, 3, 8, 102⟩,
  ⟨759, 212, 4, 8, 104⟩,
  ⟨759, 512, 4, 4, 44⟩,
  ⟨759, 513, 4, 6, 70⟩,
  ⟨759, 514, 4, 6, 70⟩,
  ⟨759, 516, 4, 4, 70⟩,
  ⟨759, 517, 4, 6, 90⟩,
  ⟨759, 528, 4, 4, 70⟩,
  ⟨759, 529, 4, 6, 90⟩,
  ⟨759, 530, 4, 6, 90⟩,
  ⟨759, 532, 4, 6, 90⟩,
  ⟨759, 533, 4, 8, 104⟩,
  ⟨759, 544, 4, 6, 70⟩,
  ⟨759, 545, 4, 8, 90⟩,
  ⟨759, 546, 3, 8, 90⟩,
  ⟨759, 548, 4, 6, 90⟩,
  ⟨759, 549, 3, 8, 102⟩,
  ⟨759, 576, 4, 6, 70⟩,
  ⟨759, 578, 4, 8, 90⟩,
  ⟨759, 580, 4, 6, 90⟩,
  ⟨759, 592, 4, 6, 90⟩,
  ⟨759, 594, 3, 8, 102⟩,
  ⟨759, 596, 4, 8, 104⟩,
  ⟨759, 640, 4, 6, 70⟩,
  ⟨759, 641, 3, 8, 90⟩,
  ⟨759, 642, 3, 8, 88⟩,
  ⟨759, 644, 4, 6, 90⟩,
  ⟨759, 645, 3, 8, 100⟩,
  ⟨759, 656, 4, 6, 90⟩,
  ⟨759, 657, 3, 8, 100⟩,
  ⟨759, 658, 3, 8, 98⟩,
  ⟨759, 660, 4, 8, 104⟩,
  ⟨759, 672, 3, 8, 88⟩,
  ⟨759, 673, 3, 8, 94⟩,
  ⟨759, 674, 3, 8, 92⟩,
  ⟨759, 676, 3, 8, 98⟩,
  ⟨759, 704, 3, 8, 90⟩,
  ⟨759, 706, 3, 8, 94⟩,
  ⟨759, 708, 3, 8, 100⟩,
  ⟨759, 720, 3, 8, 100⟩]

theorem erdos1011PriceS10A4L7Range759Keys : erdos1011PriceS10A4L7Range759Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range759Domain 759 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range759Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range759Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range759 {R J : Nat}
    (hR : 759 ≤ R ∧ R < 760) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range759Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range759Keys erdos1011PriceS10A4L7Range759Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range759
