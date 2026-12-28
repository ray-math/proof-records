import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange862Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange862Table : List Erdos1011PriceWitness := [
  ⟨862, 2, 6, 4, 52⟩,
  ⟨862, 4, 6, 6, 52⟩,
  ⟨862, 8, 6, 6, 52⟩,
  ⟨862, 10, 6, 6, 84⟩,
  ⟨862, 16, 6, 4, 52⟩,
  ⟨862, 18, 6, 6, 84⟩,
  ⟨862, 20, 6, 6, 84⟩,
  ⟨862, 64, 6, 6, 52⟩,
  ⟨862, 66, 6, 6, 84⟩,
  ⟨862, 68, 6, 8, 84⟩,
  ⟨862, 72, 6, 8, 84⟩,
  ⟨862, 74, 6, 8, 106⟩,
  ⟨862, 80, 6, 6, 84⟩,
  ⟨862, 82, 6, 8, 106⟩,
  ⟨862, 84, 6, 8, 106⟩,
  ⟨862, 256, 6, 6, 52⟩,
  ⟨862, 258, 6, 6, 84⟩,
  ⟨862, 260, 6, 8, 84⟩,
  ⟨862, 264, 6, 8, 84⟩,
  ⟨862, 266, 6, 8, 106⟩,
  ⟨862, 272, 6, 6, 84⟩,
  ⟨862, 274, 6, 8, 106⟩,
  ⟨862, 276, 6, 8, 106⟩,
  ⟨862, 320, 6, 8, 84⟩,
  ⟨862, 322, 6, 8, 106⟩,
  ⟨862, 324, 4, 10, 106⟩,
  ⟨862, 328, 4, 10, 106⟩,
  ⟨862, 330, 4, 10, 116⟩,
  ⟨862, 336, 6, 8, 106⟩,
  ⟨862, 338, 5, 10, 120⟩,
  ⟨862, 340, 4, 10, 116⟩,
  ⟨862, 512, 6, 6, 52⟩,
  ⟨862, 514, 6, 6, 84⟩,
  ⟨862, 516, 6, 8, 84⟩,
  ⟨862, 520, 6, 8, 84⟩,
  ⟨862, 522, 6, 8, 106⟩,
  ⟨862, 528, 6, 6, 84⟩,
  ⟨862, 530, 6, 8, 106⟩,
  ⟨862, 532, 6, 8, 106⟩,
  ⟨862, 576, 6, 8, 84⟩,
  ⟨862, 578, 6, 8, 106⟩,
  ⟨862, 580, 4, 10, 106⟩,
  ⟨862, 584, 4, 10, 106⟩,
  ⟨862, 586, 4, 10, 116⟩,
  ⟨862, 592, 6, 8, 106⟩,
  ⟨862, 594, 5, 10, 120⟩,
  ⟨862, 596, 4, 10, 116⟩,
  ⟨862, 768, 6, 8, 84⟩,
  ⟨862, 770, 6, 8, 106⟩,
  ⟨862, 772, 4, 10, 106⟩,
  ⟨862, 776, 4, 10, 106⟩,
  ⟨862, 778, 4, 10, 116⟩,
  ⟨862, 784, 6, 8, 106⟩,
  ⟨862, 786, 5, 10, 120⟩,
  ⟨862, 788, 4, 10, 116⟩,
  ⟨862, 832, 4, 10, 104⟩,
  ⟨862, 834, 4, 10, 114⟩,
  ⟨862, 836, 4, 12, 112⟩,
  ⟨862, 840, 4, 12, 112⟩,
  ⟨862, 842, 4, 12, 116⟩,
  ⟨862, 848, 4, 10, 114⟩,
  ⟨862, 850, 4, 12, 122⟩,
  ⟨862, 852, 4, 12, 116⟩]

theorem erdos1011PriceS10A7L5EdgeRange862Keys : erdos1011PriceS10A7L5EdgeRange862Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange862Domain 862 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange862Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange862Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange862 {R J : Nat}
    (hR : 862 ≤ R ∧ R < 863) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange862Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange862Keys erdos1011PriceS10A7L5EdgeRange862Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange862
