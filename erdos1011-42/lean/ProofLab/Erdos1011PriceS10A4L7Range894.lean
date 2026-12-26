import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range894Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range894Table : List Erdos1011PriceWitness := [
  ⟨894, 2, 4, 2, 44⟩,
  ⟨894, 4, 4, 4, 44⟩,
  ⟨894, 8, 4, 4, 44⟩,
  ⟨894, 10, 4, 4, 70⟩,
  ⟨894, 16, 4, 4, 44⟩,
  ⟨894, 18, 4, 4, 70⟩,
  ⟨894, 20, 4, 6, 70⟩,
  ⟨894, 32, 4, 4, 44⟩,
  ⟨894, 34, 4, 4, 70⟩,
  ⟨894, 36, 4, 6, 70⟩,
  ⟨894, 40, 4, 6, 70⟩,
  ⟨894, 42, 4, 6, 90⟩,
  ⟨894, 64, 4, 2, 44⟩,
  ⟨894, 66, 4, 4, 70⟩,
  ⟨894, 68, 4, 4, 70⟩,
  ⟨894, 72, 4, 4, 70⟩,
  ⟨894, 74, 4, 6, 90⟩,
  ⟨894, 80, 4, 4, 70⟩,
  ⟨894, 82, 4, 6, 90⟩,
  ⟨894, 84, 4, 6, 90⟩,
  ⟨894, 256, 4, 4, 44⟩,
  ⟨894, 258, 4, 4, 70⟩,
  ⟨894, 260, 4, 6, 70⟩,
  ⟨894, 264, 4, 6, 70⟩,
  ⟨894, 266, 4, 6, 90⟩,
  ⟨894, 272, 4, 6, 70⟩,
  ⟨894, 274, 4, 6, 90⟩,
  ⟨894, 276, 4, 8, 90⟩,
  ⟨894, 288, 4, 6, 70⟩,
  ⟨894, 290, 4, 6, 90⟩,
  ⟨894, 292, 3, 8, 90⟩,
  ⟨894, 296, 4, 8, 90⟩,
  ⟨894, 298, 3, 8, 102⟩,
  ⟨894, 320, 4, 4, 70⟩,
  ⟨894, 322, 4, 6, 90⟩,
  ⟨894, 324, 4, 6, 90⟩,
  ⟨894, 328, 4, 6, 90⟩,
  ⟨894, 330, 4, 8, 104⟩,
  ⟨894, 336, 4, 6, 90⟩,
  ⟨894, 338, 4, 8, 104⟩,
  ⟨894, 340, 3, 8, 102⟩,
  ⟨894, 512, 4, 4, 44⟩,
  ⟨894, 514, 4, 4, 70⟩,
  ⟨894, 516, 4, 6, 70⟩,
  ⟨894, 520, 4, 6, 70⟩,
  ⟨894, 522, 4, 6, 90⟩,
  ⟨894, 528, 4, 6, 70⟩,
  ⟨894, 530, 4, 6, 90⟩,
  ⟨894, 532, 4, 8, 90⟩,
  ⟨894, 544, 4, 6, 70⟩,
  ⟨894, 546, 4, 6, 90⟩,
  ⟨894, 548, 3, 8, 90⟩,
  ⟨894, 552, 4, 8, 90⟩,
  ⟨894, 554, 3, 8, 102⟩,
  ⟨894, 576, 4, 4, 70⟩,
  ⟨894, 578, 4, 6, 90⟩,
  ⟨894, 580, 4, 6, 90⟩,
  ⟨894, 584, 4, 6, 90⟩,
  ⟨894, 586, 4, 8, 104⟩,
  ⟨894, 592, 4, 6, 90⟩,
  ⟨894, 594, 4, 8, 104⟩,
  ⟨894, 596, 3, 8, 102⟩,
  ⟨894, 768, 4, 6, 70⟩,
  ⟨894, 770, 4, 6, 90⟩,
  ⟨894, 772, 3, 8, 88⟩,
  ⟨894, 776, 3, 8, 90⟩,
  ⟨894, 778, 3, 8, 100⟩,
  ⟨894, 784, 3, 8, 90⟩,
  ⟨894, 786, 3, 8, 100⟩,
  ⟨894, 788, 3, 8, 94⟩,
  ⟨894, 800, 3, 8, 88⟩,
  ⟨894, 802, 3, 8, 98⟩,
  ⟨894, 804, 3, 8, 92⟩,
  ⟨894, 808, 3, 8, 94⟩,
  ⟨894, 832, 4, 6, 90⟩,
  ⟨894, 834, 4, 8, 104⟩,
  ⟨894, 836, 3, 8, 98⟩,
  ⟨894, 840, 3, 8, 100⟩,
  ⟨894, 848, 3, 8, 100⟩]

theorem erdos1011PriceS10A4L7Range894Keys : erdos1011PriceS10A4L7Range894Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range894Domain 894 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range894Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range894Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range894 {R J : Nat}
    (hR : 894 ≤ R ∧ R < 895) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range894Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range894Keys erdos1011PriceS10A4L7Range894Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range894
