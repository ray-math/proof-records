import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range915Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range915Table : List Erdos1011PriceWitness := [
  ⟨915, 1, 6, 6, 36⟩,
  ⟨915, 2, 6, 6, 36⟩,
  ⟨915, 16, 6, 4, 36⟩,
  ⟨915, 17, 6, 6, 60⟩,
  ⟨915, 18, 6, 6, 60⟩,
  ⟨915, 128, 6, 6, 36⟩,
  ⟨915, 129, 6, 6, 64⟩,
  ⟨915, 130, 6, 6, 64⟩,
  ⟨915, 144, 6, 6, 62⟩,
  ⟨915, 145, 6, 8, 78⟩,
  ⟨915, 146, 6, 8, 78⟩,
  ⟨915, 256, 6, 6, 36⟩,
  ⟨915, 257, 6, 6, 64⟩,
  ⟨915, 258, 6, 6, 64⟩,
  ⟨915, 272, 6, 6, 62⟩,
  ⟨915, 273, 6, 8, 78⟩,
  ⟨915, 274, 6, 8, 78⟩,
  ⟨915, 384, 6, 8, 64⟩,
  ⟨915, 385, 4, 8, 74⟩,
  ⟨915, 386, 4, 8, 74⟩,
  ⟨915, 400, 4, 8, 76⟩,
  ⟨915, 401, 4, 8, 76⟩,
  ⟨915, 402, 4, 8, 76⟩,
  ⟨915, 512, 6, 6, 36⟩,
  ⟨915, 513, 6, 6, 64⟩,
  ⟨915, 514, 6, 6, 64⟩,
  ⟨915, 528, 6, 6, 62⟩,
  ⟨915, 529, 6, 8, 78⟩,
  ⟨915, 530, 6, 8, 78⟩,
  ⟨915, 640, 6, 8, 64⟩,
  ⟨915, 641, 4, 8, 74⟩,
  ⟨915, 642, 4, 8, 74⟩,
  ⟨915, 656, 4, 8, 76⟩,
  ⟨915, 657, 4, 8, 76⟩,
  ⟨915, 658, 4, 8, 76⟩,
  ⟨915, 768, 6, 8, 64⟩,
  ⟨915, 769, 4, 8, 74⟩,
  ⟨915, 770, 4, 8, 74⟩,
  ⟨915, 784, 4, 8, 76⟩,
  ⟨915, 785, 4, 8, 76⟩,
  ⟨915, 786, 4, 8, 76⟩,
  ⟨915, 896, 4, 8, 70⟩,
  ⟨915, 897, 3, 8, 70⟩,
  ⟨915, 898, 3, 8, 70⟩,
  ⟨915, 912, 4, 8, 72⟩,
  ⟨916, 4, 8, 4, 38⟩,
  ⟨916, 16, 8, 4, 38⟩,
  ⟨916, 20, 8, 6, 60⟩,
  ⟨916, 128, 8, 8, 40⟩,
  ⟨916, 132, 6, 8, 64⟩,
  ⟨916, 144, 6, 8, 64⟩,
  ⟨916, 148, 6, 8, 72⟩,
  ⟨916, 256, 8, 8, 40⟩,
  ⟨916, 260, 6, 8, 64⟩,
  ⟨916, 272, 6, 8, 64⟩,
  ⟨916, 276, 6, 8, 72⟩,
  ⟨916, 384, 6, 8, 58⟩,
  ⟨916, 388, 6, 8, 66⟩,
  ⟨916, 400, 6, 8, 66⟩,
  ⟨916, 404, 6, 8, 62⟩,
  ⟨916, 512, 8, 8, 40⟩,
  ⟨916, 516, 6, 8, 64⟩,
  ⟨916, 528, 6, 8, 64⟩,
  ⟨916, 532, 6, 8, 72⟩,
  ⟨916, 640, 6, 8, 58⟩,
  ⟨916, 644, 6, 8, 66⟩,
  ⟨916, 656, 6, 8, 66⟩,
  ⟨916, 660, 6, 8, 62⟩,
  ⟨916, 768, 6, 8, 58⟩,
  ⟨916, 772, 6, 8, 66⟩,
  ⟨916, 784, 6, 8, 66⟩,
  ⟨916, 788, 6, 8, 62⟩,
  ⟨916, 896, 4, 8, 52⟩,
  ⟨916, 900, 2, 8, 50⟩,
  ⟨916, 912, 2, 8, 50⟩]

theorem erdos1011PriceS10A4L7Range915Keys : erdos1011PriceS10A4L7Range915Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range915Domain 915 2 := by decide +kernel

theorem erdos1011PriceS10A4L7Range915Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range915Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range915 {R J : Nat}
    (hR : 915 ≤ R ∧ R < 917) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range915Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range915Keys erdos1011PriceS10A4L7Range915Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range915
