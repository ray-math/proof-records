import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range849Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range849Table : List Erdos1011PriceWitness := [
  ⟨849, 1, 8, 8, 40⟩,
  ⟨849, 16, 8, 8, 40⟩,
  ⟨849, 64, 8, 8, 40⟩,
  ⟨849, 65, 8, 8, 64⟩,
  ⟨849, 80, 8, 8, 64⟩,
  ⟨849, 256, 8, 8, 40⟩,
  ⟨849, 257, 8, 8, 64⟩,
  ⟨849, 272, 8, 8, 64⟩,
  ⟨849, 320, 8, 8, 64⟩,
  ⟨849, 321, 8, 8, 72⟩,
  ⟨849, 336, 8, 8, 72⟩,
  ⟨849, 512, 8, 8, 40⟩,
  ⟨849, 513, 8, 8, 64⟩,
  ⟨849, 528, 8, 8, 64⟩,
  ⟨849, 576, 8, 8, 64⟩,
  ⟨849, 577, 8, 8, 72⟩,
  ⟨849, 592, 8, 8, 72⟩,
  ⟨849, 768, 8, 8, 64⟩,
  ⟨849, 769, 8, 8, 72⟩,
  ⟨849, 784, 8, 8, 72⟩,
  ⟨849, 832, 6, 8, 68⟩,
  ⟨849, 833, 6, 8, 60⟩,
  ⟨849, 848, 6, 8, 60⟩,
  ⟨850, 2, 8, 6, 40⟩,
  ⟨850, 16, 8, 6, 40⟩,
  ⟨850, 18, 8, 8, 64⟩,
  ⟨850, 64, 8, 8, 40⟩,
  ⟨850, 66, 8, 8, 64⟩,
  ⟨850, 80, 8, 8, 64⟩,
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
  ⟨850, 768, 8, 8, 64⟩,
  ⟨850, 770, 8, 8, 72⟩,
  ⟨850, 784, 8, 8, 72⟩,
  ⟨850, 786, 8, 8, 64⟩,
  ⟨850, 832, 6, 8, 64⟩,
  ⟨850, 834, 4, 8, 58⟩,
  ⟨850, 848, 4, 8, 58⟩]

theorem erdos1011PriceS10A4L5Range849Keys : erdos1011PriceS10A4L5Range849Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range849Domain 849 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range849Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range849Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range849 {R J : Nat}
    (hR : 849 ≤ R ∧ R < 851) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range849Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range849Keys erdos1011PriceS10A4L5Range849Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range849
