import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange911Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange911Table : List Erdos1011PriceWitness := [
  ⟨911, 1, 6, 4, 52⟩,
  ⟨911, 2, 6, 6, 52⟩,
  ⟨911, 4, 6, 6, 52⟩,
  ⟨911, 5, 6, 6, 84⟩,
  ⟨911, 8, 6, 4, 52⟩,
  ⟨911, 9, 6, 6, 84⟩,
  ⟨911, 10, 6, 6, 84⟩,
  ⟨911, 128, 6, 6, 52⟩,
  ⟨911, 129, 6, 6, 84⟩,
  ⟨911, 130, 6, 8, 84⟩,
  ⟨911, 132, 6, 8, 84⟩,
  ⟨911, 133, 6, 8, 106⟩,
  ⟨911, 136, 6, 6, 84⟩,
  ⟨911, 137, 6, 8, 106⟩,
  ⟨911, 138, 6, 8, 106⟩,
  ⟨911, 256, 6, 6, 52⟩,
  ⟨911, 257, 6, 6, 84⟩,
  ⟨911, 258, 6, 8, 84⟩,
  ⟨911, 260, 6, 8, 84⟩,
  ⟨911, 261, 6, 8, 106⟩,
  ⟨911, 264, 6, 6, 84⟩,
  ⟨911, 265, 6, 8, 106⟩,
  ⟨911, 266, 6, 8, 106⟩,
  ⟨911, 384, 6, 8, 84⟩,
  ⟨911, 385, 6, 8, 106⟩,
  ⟨911, 386, 4, 10, 106⟩,
  ⟨911, 388, 4, 10, 106⟩,
  ⟨911, 389, 4, 10, 116⟩,
  ⟨911, 392, 6, 8, 106⟩,
  ⟨911, 393, 5, 10, 120⟩,
  ⟨911, 394, 4, 10, 116⟩,
  ⟨911, 512, 6, 6, 52⟩,
  ⟨911, 513, 6, 6, 84⟩,
  ⟨911, 514, 6, 8, 84⟩,
  ⟨911, 516, 6, 8, 84⟩,
  ⟨911, 517, 6, 8, 106⟩,
  ⟨911, 520, 6, 6, 84⟩,
  ⟨911, 521, 6, 8, 106⟩,
  ⟨911, 522, 6, 8, 106⟩,
  ⟨911, 640, 6, 8, 84⟩,
  ⟨911, 641, 6, 8, 106⟩,
  ⟨911, 642, 4, 10, 106⟩,
  ⟨911, 644, 4, 10, 106⟩,
  ⟨911, 645, 4, 10, 116⟩,
  ⟨911, 648, 6, 8, 106⟩,
  ⟨911, 649, 5, 10, 120⟩,
  ⟨911, 650, 4, 10, 116⟩,
  ⟨911, 768, 6, 8, 84⟩,
  ⟨911, 769, 6, 8, 106⟩,
  ⟨911, 770, 4, 10, 106⟩,
  ⟨911, 772, 4, 10, 106⟩,
  ⟨911, 773, 4, 10, 116⟩,
  ⟨911, 776, 6, 8, 106⟩,
  ⟨911, 777, 5, 10, 120⟩,
  ⟨911, 778, 4, 10, 116⟩,
  ⟨911, 896, 4, 10, 104⟩,
  ⟨911, 897, 4, 10, 114⟩,
  ⟨911, 898, 4, 12, 112⟩,
  ⟨911, 900, 4, 12, 112⟩,
  ⟨911, 901, 4, 12, 116⟩,
  ⟨911, 904, 4, 10, 114⟩,
  ⟨911, 905, 4, 12, 122⟩,
  ⟨911, 906, 4, 12, 116⟩,
  ⟨912, 16, 10, 8, 38⟩,
  ⟨912, 128, 10, 10, 40⟩,
  ⟨912, 144, 10, 10, 60⟩,
  ⟨912, 256, 10, 10, 40⟩,
  ⟨912, 272, 10, 10, 60⟩,
  ⟨912, 384, 8, 12, 62⟩,
  ⟨912, 400, 8, 12, 66⟩,
  ⟨912, 512, 10, 10, 40⟩,
  ⟨912, 528, 10, 10, 60⟩,
  ⟨912, 640, 8, 12, 62⟩,
  ⟨912, 656, 8, 12, 66⟩,
  ⟨912, 768, 8, 12, 62⟩,
  ⟨912, 784, 8, 12, 66⟩,
  ⟨912, 896, 6, 12, 64⟩,
  ⟨912, 912, 0, 14, 56⟩]

theorem erdos1011PriceS10A7L5EdgeRange911Keys : erdos1011PriceS10A7L5EdgeRange911Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange911Domain 911 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange911Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange911Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange911 {R J : Nat}
    (hR : 911 ≤ R ∧ R < 913) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange911Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange911Keys erdos1011PriceS10A7L5EdgeRange911Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange911
