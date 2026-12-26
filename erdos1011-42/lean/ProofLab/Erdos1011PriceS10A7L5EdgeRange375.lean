import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange375Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange375Table : List Erdos1011PriceWitness := [
  ⟨375, 1, 6, 6, 52⟩,
  ⟨375, 2, 6, 6, 52⟩,
  ⟨375, 4, 6, 4, 52⟩,
  ⟨375, 5, 6, 6, 84⟩,
  ⟨375, 16, 6, 4, 52⟩,
  ⟨375, 18, 6, 6, 84⟩,
  ⟨375, 20, 6, 6, 84⟩,
  ⟨375, 32, 6, 6, 52⟩,
  ⟨375, 33, 6, 8, 84⟩,
  ⟨375, 34, 6, 8, 84⟩,
  ⟨375, 36, 6, 6, 84⟩,
  ⟨375, 37, 6, 8, 106⟩,
  ⟨375, 48, 6, 6, 84⟩,
  ⟨375, 50, 6, 8, 106⟩,
  ⟨375, 52, 6, 8, 106⟩,
  ⟨375, 64, 6, 6, 52⟩,
  ⟨375, 65, 6, 8, 84⟩,
  ⟨375, 66, 6, 8, 84⟩,
  ⟨375, 68, 6, 6, 84⟩,
  ⟨375, 69, 6, 8, 106⟩,
  ⟨375, 80, 6, 6, 84⟩,
  ⟨375, 82, 6, 8, 106⟩,
  ⟨375, 84, 6, 8, 106⟩,
  ⟨375, 96, 6, 8, 84⟩,
  ⟨375, 97, 4, 10, 106⟩,
  ⟨375, 98, 4, 10, 106⟩,
  ⟨375, 100, 6, 8, 106⟩,
  ⟨375, 101, 4, 10, 116⟩,
  ⟨375, 112, 6, 8, 106⟩,
  ⟨375, 114, 4, 10, 116⟩,
  ⟨375, 116, 5, 10, 120⟩,
  ⟨375, 256, 6, 6, 52⟩,
  ⟨375, 257, 6, 8, 84⟩,
  ⟨375, 258, 6, 8, 84⟩,
  ⟨375, 260, 6, 6, 84⟩,
  ⟨375, 261, 6, 8, 106⟩,
  ⟨375, 272, 6, 6, 84⟩,
  ⟨375, 274, 6, 8, 106⟩,
  ⟨375, 276, 6, 8, 106⟩,
  ⟨375, 288, 6, 8, 84⟩,
  ⟨375, 289, 4, 10, 106⟩,
  ⟨375, 290, 4, 10, 106⟩,
  ⟨375, 292, 6, 8, 106⟩,
  ⟨375, 293, 4, 10, 116⟩,
  ⟨375, 304, 6, 8, 106⟩,
  ⟨375, 306, 4, 10, 116⟩,
  ⟨375, 308, 5, 10, 120⟩,
  ⟨375, 320, 6, 8, 84⟩,
  ⟨375, 321, 4, 10, 106⟩,
  ⟨375, 322, 4, 10, 106⟩,
  ⟨375, 324, 6, 8, 106⟩,
  ⟨375, 325, 4, 10, 116⟩,
  ⟨375, 336, 6, 8, 106⟩,
  ⟨375, 338, 4, 10, 116⟩,
  ⟨375, 340, 5, 10, 120⟩,
  ⟨375, 352, 4, 10, 104⟩,
  ⟨375, 353, 4, 12, 112⟩,
  ⟨375, 354, 4, 12, 112⟩,
  ⟨375, 356, 4, 10, 114⟩,
  ⟨375, 357, 4, 12, 116⟩,
  ⟨375, 368, 4, 10, 114⟩,
  ⟨375, 370, 4, 12, 116⟩,
  ⟨375, 372, 4, 12, 122⟩]

theorem erdos1011PriceS10A7L5EdgeRange375Keys : erdos1011PriceS10A7L5EdgeRange375Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange375Domain 375 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange375Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange375Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange375 {R J : Nat}
    (hR : 375 ≤ R ∧ R < 376) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange375Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange375Keys erdos1011PriceS10A7L5EdgeRange375Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange375
