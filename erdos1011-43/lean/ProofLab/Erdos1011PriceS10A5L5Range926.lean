import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range926Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range926Table : List Erdos1011PriceWitness := [
  ⟨926, 2, 6, 4, 52⟩,
  ⟨926, 4, 6, 6, 52⟩,
  ⟨926, 8, 6, 6, 52⟩,
  ⟨926, 10, 6, 6, 84⟩,
  ⟨926, 16, 6, 4, 52⟩,
  ⟨926, 18, 6, 6, 84⟩,
  ⟨926, 20, 6, 6, 84⟩,
  ⟨926, 128, 6, 6, 52⟩,
  ⟨926, 130, 6, 6, 84⟩,
  ⟨926, 132, 6, 8, 84⟩,
  ⟨926, 136, 6, 8, 84⟩,
  ⟨926, 138, 6, 8, 106⟩,
  ⟨926, 144, 6, 6, 84⟩,
  ⟨926, 146, 6, 8, 106⟩,
  ⟨926, 148, 6, 8, 106⟩,
  ⟨926, 256, 6, 6, 52⟩,
  ⟨926, 258, 6, 6, 84⟩,
  ⟨926, 260, 6, 8, 84⟩,
  ⟨926, 264, 6, 8, 84⟩,
  ⟨926, 266, 6, 8, 106⟩,
  ⟨926, 272, 6, 6, 84⟩,
  ⟨926, 274, 6, 8, 106⟩,
  ⟨926, 276, 6, 8, 106⟩,
  ⟨926, 384, 6, 8, 84⟩,
  ⟨926, 386, 6, 8, 106⟩,
  ⟨926, 388, 4, 10, 104⟩,
  ⟨926, 392, 4, 10, 104⟩,
  ⟨926, 394, 4, 10, 112⟩,
  ⟨926, 400, 6, 8, 106⟩,
  ⟨926, 402, 5, 10, 118⟩,
  ⟨926, 404, 4, 10, 112⟩,
  ⟨926, 512, 6, 6, 52⟩,
  ⟨926, 514, 6, 6, 84⟩,
  ⟨926, 516, 6, 8, 84⟩,
  ⟨926, 520, 6, 8, 84⟩,
  ⟨926, 522, 6, 8, 106⟩,
  ⟨926, 528, 6, 6, 84⟩,
  ⟨926, 530, 6, 8, 106⟩,
  ⟨926, 532, 6, 8, 106⟩,
  ⟨926, 640, 6, 8, 84⟩,
  ⟨926, 642, 6, 8, 106⟩,
  ⟨926, 644, 4, 10, 104⟩,
  ⟨926, 648, 4, 10, 104⟩,
  ⟨926, 650, 4, 10, 112⟩,
  ⟨926, 656, 6, 8, 106⟩,
  ⟨926, 658, 5, 10, 118⟩,
  ⟨926, 660, 4, 10, 112⟩,
  ⟨926, 768, 6, 8, 84⟩,
  ⟨926, 770, 6, 8, 106⟩,
  ⟨926, 772, 4, 10, 104⟩,
  ⟨926, 776, 4, 10, 104⟩,
  ⟨926, 778, 4, 10, 112⟩,
  ⟨926, 784, 6, 8, 106⟩,
  ⟨926, 786, 5, 10, 118⟩,
  ⟨926, 788, 4, 10, 112⟩,
  ⟨926, 896, 4, 10, 102⟩,
  ⟨926, 898, 4, 10, 110⟩,
  ⟨926, 900, 4, 10, 102⟩,
  ⟨926, 904, 4, 10, 102⟩,
  ⟨926, 906, 4, 10, 102⟩,
  ⟨926, 912, 4, 10, 110⟩,
  ⟨926, 914, 4, 10, 110⟩,
  ⟨926, 916, 4, 10, 102⟩]

theorem erdos1011PriceS10A5L5Range926Keys : erdos1011PriceS10A5L5Range926Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range926Domain 926 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range926Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range926Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range926 {R J : Nat}
    (hR : 926 ≤ R ∧ R < 927) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range926Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range926Keys erdos1011PriceS10A5L5Range926Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range926
