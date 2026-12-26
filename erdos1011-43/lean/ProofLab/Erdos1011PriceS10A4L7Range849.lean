import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range849Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range849Table : List Erdos1011PriceWitness := [
  ⟨849, 1, 8, 8, 40⟩,
  ⟨849, 16, 8, 6, 38⟩,
  ⟨849, 17, 8, 8, 64⟩,
  ⟨849, 64, 8, 6, 40⟩,
  ⟨849, 80, 8, 8, 64⟩,
  ⟨849, 256, 8, 8, 40⟩,
  ⟨849, 257, 6, 8, 64⟩,
  ⟨849, 272, 8, 8, 64⟩,
  ⟨849, 273, 6, 8, 72⟩,
  ⟨849, 320, 8, 8, 64⟩,
  ⟨849, 336, 8, 8, 72⟩,
  ⟨849, 512, 8, 8, 40⟩,
  ⟨849, 513, 6, 8, 64⟩,
  ⟨849, 528, 8, 8, 64⟩,
  ⟨849, 529, 6, 8, 72⟩,
  ⟨849, 576, 8, 8, 64⟩,
  ⟨849, 592, 8, 8, 72⟩,
  ⟨849, 768, 6, 8, 58⟩,
  ⟨849, 769, 6, 8, 62⟩,
  ⟨849, 784, 6, 8, 66⟩,
  ⟨849, 785, 6, 8, 58⟩,
  ⟨849, 832, 6, 8, 64⟩,
  ⟨849, 848, 6, 8, 60⟩,
  ⟨850, 2, 8, 6, 40⟩,
  ⟨850, 16, 8, 6, 40⟩,
  ⟨850, 18, 8, 6, 64⟩,
  ⟨850, 64, 8, 6, 38⟩,
  ⟨850, 66, 8, 6, 64⟩,
  ⟨850, 80, 8, 6, 64⟩,
  ⟨850, 82, 8, 8, 72⟩,
  ⟨850, 256, 8, 8, 40⟩,
  ⟨850, 258, 8, 8, 64⟩,
  ⟨850, 272, 8, 8, 64⟩,
  ⟨850, 274, 8, 8, 72⟩,
  ⟨850, 320, 8, 8, 64⟩,
  ⟨850, 322, 8, 8, 72⟩,
  ⟨850, 336, 8, 8, 72⟩,
  ⟨850, 338, 8, 8, 64⟩,
  ⟨850, 512, 8, 8, 40⟩,
  ⟨850, 514, 8, 8, 64⟩,
  ⟨850, 528, 8, 8, 64⟩,
  ⟨850, 530, 8, 8, 72⟩,
  ⟨850, 576, 8, 8, 64⟩,
  ⟨850, 578, 8, 8, 72⟩,
  ⟨850, 592, 8, 8, 72⟩,
  ⟨850, 594, 8, 8, 64⟩,
  ⟨850, 768, 6, 8, 56⟩,
  ⟨850, 770, 4, 8, 62⟩,
  ⟨850, 784, 4, 8, 62⟩,
  ⟨850, 786, 4, 8, 52⟩,
  ⟨850, 832, 6, 8, 64⟩,
  ⟨850, 834, 4, 8, 58⟩,
  ⟨850, 848, 4, 8, 58⟩]

theorem erdos1011PriceS10A4L7Range849Keys : erdos1011PriceS10A4L7Range849Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range849Domain 849 2 := by decide +kernel

theorem erdos1011PriceS10A4L7Range849Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range849Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range849 {R J : Nat}
    (hR : 849 ≤ R ∧ R < 851) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range849Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range849Keys erdos1011PriceS10A4L7Range849Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range849
