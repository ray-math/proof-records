import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange297Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange297Table : List Erdos1011PriceWitness := [
  ⟨297, 1, 10, 8, 44⟩,
  ⟨297, 8, 10, 8, 44⟩,
  ⟨297, 9, 10, 8, 64⟩,
  ⟨297, 32, 10, 8, 42⟩,
  ⟨297, 33, 10, 8, 64⟩,
  ⟨297, 40, 10, 8, 64⟩,
  ⟨297, 41, 10, 10, 64⟩,
  ⟨297, 256, 8, 12, 40⟩,
  ⟨297, 257, 8, 12, 58⟩,
  ⟨297, 264, 8, 12, 58⟩,
  ⟨297, 265, 6, 12, 58⟩,
  ⟨297, 288, 8, 10, 60⟩,
  ⟨297, 289, 8, 12, 62⟩,
  ⟨297, 296, 8, 12, 62⟩,
  ⟨297, 297, 0, 12, 48⟩,
  ⟨298, 2, 10, 8, 44⟩,
  ⟨298, 8, 10, 8, 42⟩,
  ⟨298, 10, 10, 8, 64⟩,
  ⟨298, 32, 10, 8, 44⟩,
  ⟨298, 34, 10, 8, 64⟩,
  ⟨298, 40, 10, 8, 64⟩,
  ⟨298, 42, 10, 10, 64⟩,
  ⟨298, 256, 8, 12, 40⟩,
  ⟨298, 258, 8, 12, 58⟩,
  ⟨298, 264, 8, 10, 60⟩,
  ⟨298, 266, 8, 12, 62⟩,
  ⟨298, 288, 8, 12, 58⟩,
  ⟨298, 290, 6, 12, 58⟩,
  ⟨298, 296, 8, 12, 62⟩,
  ⟨298, 298, 0, 12, 48⟩,
  ⟨299, 1, 10, 8, 52⟩,
  ⟨299, 2, 10, 8, 52⟩,
  ⟨299, 8, 10, 6, 50⟩,
  ⟨299, 9, 10, 8, 80⟩,
  ⟨299, 10, 10, 8, 82⟩,
  ⟨299, 32, 10, 6, 50⟩,
  ⟨299, 33, 10, 8, 82⟩,
  ⟨299, 34, 10, 8, 80⟩,
  ⟨299, 40, 10, 8, 78⟩,
  ⟨299, 41, 10, 8, 92⟩,
  ⟨299, 42, 10, 8, 92⟩,
  ⟨299, 256, 8, 10, 48⟩,
  ⟨299, 257, 8, 10, 74⟩,
  ⟨299, 258, 8, 10, 74⟩,
  ⟨299, 264, 8, 10, 74⟩,
  ⟨299, 265, 6, 10, 84⟩,
  ⟨299, 266, 6, 10, 86⟩,
  ⟨299, 288, 8, 10, 74⟩,
  ⟨299, 289, 6, 10, 86⟩,
  ⟨299, 290, 6, 10, 84⟩,
  ⟨299, 296, 8, 10, 84⟩,
  ⟨299, 297, 8, 10, 82⟩,
  ⟨299, 298, 8, 10, 82⟩,
  ⟨300, 4, 10, 10, 42⟩,
  ⟨300, 8, 10, 8, 42⟩,
  ⟨300, 32, 10, 8, 40⟩,
  ⟨300, 36, 10, 10, 62⟩,
  ⟨300, 40, 10, 10, 62⟩,
  ⟨300, 256, 8, 10, 42⟩,
  ⟨300, 260, 8, 12, 58⟩,
  ⟨300, 264, 8, 10, 60⟩,
  ⟨300, 288, 8, 10, 60⟩,
  ⟨300, 292, 8, 12, 62⟩,
  ⟨300, 296, 8, 12, 64⟩]

theorem erdos1011PriceS10A6L7EdgeRange297Keys : erdos1011PriceS10A6L7EdgeRange297Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange297Domain 297 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange297Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange297Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange297 {R J : Nat}
    (hR : 297 ≤ R ∧ R < 301) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange297Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange297Keys erdos1011PriceS10A6L7EdgeRange297Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange297
