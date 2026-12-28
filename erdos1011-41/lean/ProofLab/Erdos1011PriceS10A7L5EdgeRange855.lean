import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange855Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange855Table : List Erdos1011PriceWitness := [
  ⟨855, 1, 6, 6, 52⟩,
  ⟨855, 2, 6, 6, 52⟩,
  ⟨855, 4, 6, 4, 52⟩,
  ⟨855, 5, 6, 6, 84⟩,
  ⟨855, 16, 6, 4, 52⟩,
  ⟨855, 18, 6, 6, 84⟩,
  ⟨855, 20, 6, 6, 84⟩,
  ⟨855, 64, 6, 6, 52⟩,
  ⟨855, 65, 6, 8, 84⟩,
  ⟨855, 66, 6, 8, 84⟩,
  ⟨855, 68, 6, 6, 84⟩,
  ⟨855, 69, 6, 8, 106⟩,
  ⟨855, 80, 6, 6, 84⟩,
  ⟨855, 82, 6, 8, 106⟩,
  ⟨855, 84, 6, 8, 106⟩,
  ⟨855, 256, 6, 6, 52⟩,
  ⟨855, 257, 6, 8, 84⟩,
  ⟨855, 258, 6, 8, 84⟩,
  ⟨855, 260, 6, 6, 84⟩,
  ⟨855, 261, 6, 8, 106⟩,
  ⟨855, 272, 6, 6, 84⟩,
  ⟨855, 274, 6, 8, 106⟩,
  ⟨855, 276, 6, 8, 106⟩,
  ⟨855, 320, 6, 8, 84⟩,
  ⟨855, 321, 4, 10, 106⟩,
  ⟨855, 322, 4, 10, 106⟩,
  ⟨855, 324, 6, 8, 106⟩,
  ⟨855, 325, 4, 10, 116⟩,
  ⟨855, 336, 6, 8, 106⟩,
  ⟨855, 338, 4, 10, 116⟩,
  ⟨855, 340, 5, 10, 120⟩,
  ⟨855, 512, 6, 6, 52⟩,
  ⟨855, 513, 6, 8, 84⟩,
  ⟨855, 514, 6, 8, 84⟩,
  ⟨855, 516, 6, 6, 84⟩,
  ⟨855, 517, 6, 8, 106⟩,
  ⟨855, 528, 6, 6, 84⟩,
  ⟨855, 530, 6, 8, 106⟩,
  ⟨855, 532, 6, 8, 106⟩,
  ⟨855, 576, 6, 8, 84⟩,
  ⟨855, 577, 4, 10, 106⟩,
  ⟨855, 578, 4, 10, 106⟩,
  ⟨855, 580, 6, 8, 106⟩,
  ⟨855, 581, 4, 10, 116⟩,
  ⟨855, 592, 6, 8, 106⟩,
  ⟨855, 594, 4, 10, 116⟩,
  ⟨855, 596, 5, 10, 120⟩,
  ⟨855, 768, 6, 8, 84⟩,
  ⟨855, 769, 4, 10, 106⟩,
  ⟨855, 770, 4, 10, 106⟩,
  ⟨855, 772, 6, 8, 106⟩,
  ⟨855, 773, 4, 10, 116⟩,
  ⟨855, 784, 6, 8, 106⟩,
  ⟨855, 786, 4, 10, 116⟩,
  ⟨855, 788, 5, 10, 120⟩,
  ⟨855, 832, 4, 10, 104⟩,
  ⟨855, 833, 4, 12, 112⟩,
  ⟨855, 834, 4, 12, 112⟩,
  ⟨855, 836, 4, 10, 114⟩,
  ⟨855, 837, 4, 12, 116⟩,
  ⟨855, 848, 4, 10, 114⟩,
  ⟨855, 850, 4, 12, 116⟩,
  ⟨855, 852, 4, 12, 122⟩]

theorem erdos1011PriceS10A7L5EdgeRange855Keys : erdos1011PriceS10A7L5EdgeRange855Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange855Domain 855 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange855Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange855Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange855 {R J : Nat}
    (hR : 855 ≤ R ∧ R < 856) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange855Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange855Keys erdos1011PriceS10A7L5EdgeRange855Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange855
