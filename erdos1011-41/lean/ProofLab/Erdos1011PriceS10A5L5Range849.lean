import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range849Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range849Table : List Erdos1011PriceWitness := [
  ⟨849, 1, 8, 8, 46⟩,
  ⟨849, 16, 8, 8, 46⟩,
  ⟨849, 64, 8, 8, 46⟩,
  ⟨849, 65, 8, 10, 72⟩,
  ⟨849, 80, 8, 10, 72⟩,
  ⟨849, 256, 8, 8, 46⟩,
  ⟨849, 257, 8, 10, 72⟩,
  ⟨849, 272, 8, 10, 72⟩,
  ⟨849, 320, 8, 10, 70⟩,
  ⟨849, 321, 8, 10, 80⟩,
  ⟨849, 336, 8, 10, 80⟩,
  ⟨849, 512, 8, 8, 46⟩,
  ⟨849, 513, 8, 10, 72⟩,
  ⟨849, 528, 8, 10, 72⟩,
  ⟨849, 576, 8, 10, 70⟩,
  ⟨849, 577, 8, 10, 80⟩,
  ⟨849, 592, 8, 10, 80⟩,
  ⟨849, 768, 8, 10, 70⟩,
  ⟨849, 769, 8, 10, 80⟩,
  ⟨849, 784, 8, 10, 80⟩,
  ⟨849, 832, 6, 10, 74⟩,
  ⟨849, 833, 6, 10, 68⟩,
  ⟨849, 848, 6, 10, 68⟩,
  ⟨850, 2, 10, 6, 48⟩,
  ⟨850, 16, 10, 6, 48⟩,
  ⟨850, 18, 8, 8, 76⟩,
  ⟨850, 64, 8, 10, 50⟩,
  ⟨850, 66, 8, 10, 76⟩,
  ⟨850, 80, 8, 10, 76⟩,
  ⟨850, 82, 8, 10, 86⟩,
  ⟨850, 256, 8, 10, 50⟩,
  ⟨850, 258, 8, 10, 76⟩,
  ⟨850, 272, 8, 10, 76⟩,
  ⟨850, 274, 8, 10, 86⟩,
  ⟨850, 320, 8, 10, 72⟩,
  ⟨850, 322, 8, 10, 82⟩,
  ⟨850, 336, 8, 10, 82⟩,
  ⟨850, 338, 8, 10, 76⟩,
  ⟨850, 512, 8, 10, 50⟩,
  ⟨850, 514, 8, 10, 76⟩,
  ⟨850, 528, 8, 10, 76⟩,
  ⟨850, 530, 8, 10, 86⟩,
  ⟨850, 576, 8, 10, 72⟩,
  ⟨850, 578, 8, 10, 82⟩,
  ⟨850, 592, 8, 10, 82⟩,
  ⟨850, 594, 8, 10, 76⟩,
  ⟨850, 768, 8, 10, 72⟩,
  ⟨850, 770, 8, 10, 82⟩,
  ⟨850, 784, 8, 10, 82⟩,
  ⟨850, 786, 8, 10, 76⟩,
  ⟨850, 832, 6, 10, 70⟩,
  ⟨850, 834, 4, 10, 66⟩,
  ⟨850, 848, 4, 10, 66⟩,
  ⟨850, 850, 0, 10, 50⟩]

theorem erdos1011PriceS10A5L5Range849Keys : erdos1011PriceS10A5L5Range849Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range849Domain 849 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range849Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range849Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range849 {R J : Nat}
    (hR : 849 ≤ R ∧ R < 851) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range849Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range849Keys erdos1011PriceS10A5L5Range849Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range849
