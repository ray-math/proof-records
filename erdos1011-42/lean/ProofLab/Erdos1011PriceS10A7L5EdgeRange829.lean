import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange829Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange829Table : List Erdos1011PriceWitness := [
  ⟨829, 1, 6, 4, 52⟩,
  ⟨829, 4, 6, 4, 52⟩,
  ⟨829, 5, 6, 6, 84⟩,
  ⟨829, 8, 6, 6, 52⟩,
  ⟨829, 9, 6, 6, 84⟩,
  ⟨829, 16, 6, 6, 52⟩,
  ⟨829, 20, 6, 6, 84⟩,
  ⟨829, 32, 6, 6, 52⟩,
  ⟨829, 33, 6, 6, 84⟩,
  ⟨829, 36, 6, 6, 84⟩,
  ⟨829, 37, 6, 8, 106⟩,
  ⟨829, 40, 6, 8, 84⟩,
  ⟨829, 41, 6, 8, 106⟩,
  ⟨829, 48, 6, 8, 84⟩,
  ⟨829, 52, 6, 8, 106⟩,
  ⟨829, 256, 6, 6, 52⟩,
  ⟨829, 257, 6, 6, 84⟩,
  ⟨829, 260, 6, 6, 84⟩,
  ⟨829, 261, 6, 8, 106⟩,
  ⟨829, 264, 6, 8, 84⟩,
  ⟨829, 265, 6, 8, 106⟩,
  ⟨829, 272, 6, 8, 84⟩,
  ⟨829, 276, 6, 8, 106⟩,
  ⟨829, 288, 6, 8, 84⟩,
  ⟨829, 289, 6, 8, 106⟩,
  ⟨829, 292, 6, 8, 106⟩,
  ⟨829, 293, 5, 10, 120⟩,
  ⟨829, 296, 4, 10, 106⟩,
  ⟨829, 297, 4, 10, 116⟩,
  ⟨829, 304, 4, 10, 106⟩,
  ⟨829, 308, 4, 10, 116⟩,
  ⟨829, 512, 6, 6, 52⟩,
  ⟨829, 513, 6, 6, 84⟩,
  ⟨829, 516, 6, 6, 84⟩,
  ⟨829, 517, 6, 8, 106⟩,
  ⟨829, 520, 6, 8, 84⟩,
  ⟨829, 521, 6, 8, 106⟩,
  ⟨829, 528, 6, 8, 84⟩,
  ⟨829, 532, 6, 8, 106⟩,
  ⟨829, 544, 6, 8, 84⟩,
  ⟨829, 545, 6, 8, 106⟩,
  ⟨829, 548, 6, 8, 106⟩,
  ⟨829, 549, 5, 10, 120⟩,
  ⟨829, 552, 4, 10, 106⟩,
  ⟨829, 553, 4, 10, 116⟩,
  ⟨829, 560, 4, 10, 106⟩,
  ⟨829, 564, 4, 10, 116⟩,
  ⟨829, 768, 6, 8, 84⟩,
  ⟨829, 769, 6, 8, 106⟩,
  ⟨829, 772, 6, 8, 106⟩,
  ⟨829, 773, 5, 10, 120⟩,
  ⟨829, 776, 4, 10, 106⟩,
  ⟨829, 777, 4, 10, 116⟩,
  ⟨829, 784, 4, 10, 106⟩,
  ⟨829, 788, 4, 10, 116⟩,
  ⟨829, 800, 4, 10, 104⟩,
  ⟨829, 801, 4, 10, 114⟩,
  ⟨829, 804, 4, 10, 114⟩,
  ⟨829, 805, 4, 12, 122⟩,
  ⟨829, 808, 4, 12, 112⟩,
  ⟨829, 809, 4, 12, 116⟩,
  ⟨829, 816, 4, 12, 112⟩,
  ⟨829, 820, 4, 12, 116⟩]

theorem erdos1011PriceS10A7L5EdgeRange829Keys : erdos1011PriceS10A7L5EdgeRange829Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange829Domain 829 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange829Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange829Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange829 {R J : Nat}
    (hR : 829 ≤ R ∧ R < 830) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange829Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange829Keys erdos1011PriceS10A7L5EdgeRange829Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange829
