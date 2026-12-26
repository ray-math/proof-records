import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range763Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range763Table : List Erdos1011PriceWitness := [
  ⟨763, 1, 4, 4, 44⟩,
  ⟨763, 2, 4, 2, 44⟩,
  ⟨763, 8, 4, 2, 44⟩,
  ⟨763, 9, 4, 4, 70⟩,
  ⟨763, 10, 4, 4, 70⟩,
  ⟨763, 16, 4, 4, 44⟩,
  ⟨763, 17, 4, 6, 70⟩,
  ⟨763, 18, 4, 4, 70⟩,
  ⟨763, 32, 4, 4, 44⟩,
  ⟨763, 33, 4, 6, 70⟩,
  ⟨763, 34, 4, 4, 70⟩,
  ⟨763, 40, 4, 4, 70⟩,
  ⟨763, 41, 4, 6, 90⟩,
  ⟨763, 42, 4, 6, 90⟩,
  ⟨763, 64, 4, 4, 44⟩,
  ⟨763, 66, 4, 4, 70⟩,
  ⟨763, 72, 4, 4, 70⟩,
  ⟨763, 74, 4, 6, 90⟩,
  ⟨763, 80, 4, 6, 70⟩,
  ⟨763, 82, 4, 6, 90⟩,
  ⟨763, 128, 4, 4, 44⟩,
  ⟨763, 129, 4, 6, 70⟩,
  ⟨763, 130, 4, 4, 70⟩,
  ⟨763, 136, 4, 4, 70⟩,
  ⟨763, 137, 4, 6, 90⟩,
  ⟨763, 138, 4, 6, 90⟩,
  ⟨763, 144, 4, 6, 70⟩,
  ⟨763, 145, 3, 8, 90⟩,
  ⟨763, 146, 4, 6, 90⟩,
  ⟨763, 160, 4, 6, 70⟩,
  ⟨763, 161, 4, 8, 90⟩,
  ⟨763, 162, 4, 6, 90⟩,
  ⟨763, 168, 4, 6, 90⟩,
  ⟨763, 169, 3, 8, 102⟩,
  ⟨763, 170, 4, 8, 104⟩,
  ⟨763, 192, 4, 6, 70⟩,
  ⟨763, 194, 4, 6, 90⟩,
  ⟨763, 200, 4, 6, 90⟩,
  ⟨763, 202, 4, 8, 104⟩,
  ⟨763, 208, 4, 8, 90⟩,
  ⟨763, 210, 3, 8, 102⟩,
  ⟨763, 512, 4, 4, 44⟩,
  ⟨763, 513, 4, 6, 70⟩,
  ⟨763, 514, 4, 4, 70⟩,
  ⟨763, 520, 4, 4, 70⟩,
  ⟨763, 521, 4, 6, 90⟩,
  ⟨763, 522, 4, 6, 90⟩,
  ⟨763, 528, 4, 6, 70⟩,
  ⟨763, 529, 3, 8, 90⟩,
  ⟨763, 530, 4, 6, 90⟩,
  ⟨763, 544, 4, 6, 70⟩,
  ⟨763, 545, 4, 8, 90⟩,
  ⟨763, 546, 4, 6, 90⟩,
  ⟨763, 552, 4, 6, 90⟩,
  ⟨763, 553, 3, 8, 102⟩,
  ⟨763, 554, 4, 8, 104⟩,
  ⟨763, 576, 4, 6, 70⟩,
  ⟨763, 578, 4, 6, 90⟩,
  ⟨763, 584, 4, 6, 90⟩,
  ⟨763, 586, 4, 8, 104⟩,
  ⟨763, 592, 4, 8, 90⟩,
  ⟨763, 594, 3, 8, 102⟩,
  ⟨763, 640, 4, 6, 70⟩,
  ⟨763, 641, 3, 8, 88⟩,
  ⟨763, 642, 4, 6, 90⟩,
  ⟨763, 648, 4, 6, 90⟩,
  ⟨763, 649, 3, 8, 98⟩,
  ⟨763, 650, 4, 8, 104⟩,
  ⟨763, 656, 3, 8, 88⟩,
  ⟨763, 657, 3, 8, 92⟩,
  ⟨763, 658, 3, 8, 98⟩,
  ⟨763, 672, 3, 8, 90⟩,
  ⟨763, 673, 3, 8, 94⟩,
  ⟨763, 674, 3, 8, 100⟩,
  ⟨763, 680, 3, 8, 100⟩,
  ⟨763, 704, 3, 8, 90⟩,
  ⟨763, 706, 3, 8, 100⟩,
  ⟨763, 712, 3, 8, 100⟩,
  ⟨763, 720, 3, 8, 94⟩]

theorem erdos1011PriceS10A4L7Range763Keys : erdos1011PriceS10A4L7Range763Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range763Domain 763 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range763Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range763Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range763 {R J : Nat}
    (hR : 763 ≤ R ∧ R < 764) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range763Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range763Keys erdos1011PriceS10A4L7Range763Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range763
