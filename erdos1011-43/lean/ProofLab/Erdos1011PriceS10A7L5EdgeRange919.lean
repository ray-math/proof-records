import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange919Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange919Table : List Erdos1011PriceWitness := [
  ⟨919, 1, 6, 6, 52⟩,
  ⟨919, 2, 6, 6, 52⟩,
  ⟨919, 4, 6, 4, 52⟩,
  ⟨919, 5, 6, 6, 84⟩,
  ⟨919, 16, 6, 4, 52⟩,
  ⟨919, 18, 6, 6, 84⟩,
  ⟨919, 20, 6, 6, 84⟩,
  ⟨919, 128, 6, 6, 52⟩,
  ⟨919, 129, 6, 8, 84⟩,
  ⟨919, 130, 6, 8, 84⟩,
  ⟨919, 132, 6, 6, 84⟩,
  ⟨919, 133, 6, 8, 106⟩,
  ⟨919, 144, 6, 6, 84⟩,
  ⟨919, 146, 6, 8, 106⟩,
  ⟨919, 148, 6, 8, 106⟩,
  ⟨919, 256, 6, 6, 52⟩,
  ⟨919, 257, 6, 8, 84⟩,
  ⟨919, 258, 6, 8, 84⟩,
  ⟨919, 260, 6, 6, 84⟩,
  ⟨919, 261, 6, 8, 106⟩,
  ⟨919, 272, 6, 6, 84⟩,
  ⟨919, 274, 6, 8, 106⟩,
  ⟨919, 276, 6, 8, 106⟩,
  ⟨919, 384, 6, 8, 84⟩,
  ⟨919, 385, 4, 10, 106⟩,
  ⟨919, 386, 4, 10, 106⟩,
  ⟨919, 388, 6, 8, 106⟩,
  ⟨919, 389, 4, 10, 116⟩,
  ⟨919, 400, 6, 8, 106⟩,
  ⟨919, 402, 4, 10, 116⟩,
  ⟨919, 404, 5, 10, 120⟩,
  ⟨919, 512, 6, 6, 52⟩,
  ⟨919, 513, 6, 8, 84⟩,
  ⟨919, 514, 6, 8, 84⟩,
  ⟨919, 516, 6, 6, 84⟩,
  ⟨919, 517, 6, 8, 106⟩,
  ⟨919, 528, 6, 6, 84⟩,
  ⟨919, 530, 6, 8, 106⟩,
  ⟨919, 532, 6, 8, 106⟩,
  ⟨919, 640, 6, 8, 84⟩,
  ⟨919, 641, 4, 10, 106⟩,
  ⟨919, 642, 4, 10, 106⟩,
  ⟨919, 644, 6, 8, 106⟩,
  ⟨919, 645, 4, 10, 116⟩,
  ⟨919, 656, 6, 8, 106⟩,
  ⟨919, 658, 4, 10, 116⟩,
  ⟨919, 660, 5, 10, 120⟩,
  ⟨919, 768, 6, 8, 84⟩,
  ⟨919, 769, 4, 10, 106⟩,
  ⟨919, 770, 4, 10, 106⟩,
  ⟨919, 772, 6, 8, 106⟩,
  ⟨919, 773, 4, 10, 116⟩,
  ⟨919, 784, 6, 8, 106⟩,
  ⟨919, 786, 4, 10, 116⟩,
  ⟨919, 788, 5, 10, 120⟩,
  ⟨919, 896, 4, 10, 104⟩,
  ⟨919, 897, 4, 12, 112⟩,
  ⟨919, 898, 4, 12, 112⟩,
  ⟨919, 900, 4, 10, 114⟩,
  ⟨919, 901, 4, 12, 116⟩,
  ⟨919, 912, 4, 10, 114⟩,
  ⟨919, 914, 4, 12, 116⟩,
  ⟨919, 916, 4, 12, 122⟩]

theorem erdos1011PriceS10A7L5EdgeRange919Keys : erdos1011PriceS10A7L5EdgeRange919Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange919Domain 919 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange919Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange919Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange919 {R J : Nat}
    (hR : 919 ≤ R ∧ R < 920) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange919Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange919Keys erdos1011PriceS10A7L5EdgeRange919Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange919
