import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange379Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange379Table : List Erdos1011PriceWitness := [
  ⟨379, 1, 4, 4, 38⟩,
  ⟨379, 2, 4, 2, 38⟩,
  ⟨379, 8, 4, 2, 38⟩,
  ⟨379, 9, 4, 4, 60⟩,
  ⟨379, 10, 4, 4, 60⟩,
  ⟨379, 16, 4, 4, 38⟩,
  ⟨379, 18, 4, 4, 60⟩,
  ⟨379, 32, 4, 4, 38⟩,
  ⟨379, 33, 4, 6, 60⟩,
  ⟨379, 34, 4, 4, 60⟩,
  ⟨379, 40, 4, 4, 60⟩,
  ⟨379, 41, 4, 6, 76⟩,
  ⟨379, 42, 4, 6, 76⟩,
  ⟨379, 48, 4, 6, 60⟩,
  ⟨379, 50, 4, 6, 76⟩,
  ⟨379, 64, 4, 4, 38⟩,
  ⟨379, 65, 4, 6, 60⟩,
  ⟨379, 66, 4, 4, 60⟩,
  ⟨379, 72, 4, 4, 60⟩,
  ⟨379, 73, 4, 6, 76⟩,
  ⟨379, 74, 4, 6, 76⟩,
  ⟨379, 80, 4, 6, 60⟩,
  ⟨379, 82, 4, 6, 76⟩,
  ⟨379, 96, 4, 6, 60⟩,
  ⟨379, 97, 3, 8, 77⟩,
  ⟨379, 98, 4, 6, 76⟩,
  ⟨379, 104, 4, 6, 76⟩,
  ⟨379, 105, 3, 8, 87⟩,
  ⟨379, 106, 4, 8, 88⟩,
  ⟨379, 112, 3, 8, 77⟩,
  ⟨379, 114, 3, 8, 87⟩,
  ⟨379, 256, 4, 4, 38⟩,
  ⟨379, 257, 4, 6, 60⟩,
  ⟨379, 258, 4, 4, 60⟩,
  ⟨379, 264, 4, 4, 60⟩,
  ⟨379, 265, 4, 6, 76⟩,
  ⟨379, 266, 4, 6, 76⟩,
  ⟨379, 272, 4, 6, 60⟩,
  ⟨379, 274, 4, 6, 76⟩,
  ⟨379, 288, 4, 6, 60⟩,
  ⟨379, 289, 3, 8, 77⟩,
  ⟨379, 290, 4, 6, 76⟩,
  ⟨379, 296, 4, 6, 76⟩,
  ⟨379, 297, 3, 8, 87⟩,
  ⟨379, 298, 4, 8, 88⟩,
  ⟨379, 304, 3, 8, 77⟩,
  ⟨379, 306, 3, 8, 87⟩,
  ⟨379, 320, 4, 6, 60⟩,
  ⟨379, 321, 3, 8, 77⟩,
  ⟨379, 322, 4, 6, 76⟩,
  ⟨379, 328, 4, 6, 76⟩,
  ⟨379, 329, 3, 8, 87⟩,
  ⟨379, 330, 4, 8, 88⟩,
  ⟨379, 336, 3, 8, 77⟩,
  ⟨379, 338, 3, 8, 87⟩,
  ⟨379, 352, 3, 8, 76⟩,
  ⟨379, 353, 2, 10, 82⟩,
  ⟨379, 354, 2, 10, 84⟩,
  ⟨379, 360, 2, 10, 84⟩,
  ⟨379, 361, 2, 10, 86⟩,
  ⟨379, 362, 2, 10, 88⟩,
  ⟨379, 368, 2, 10, 82⟩,
  ⟨379, 370, 2, 10, 86⟩]

theorem erdos1011PriceS9A6L5EdgeRange379Keys : erdos1011PriceS9A6L5EdgeRange379Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange379Domain 379 1 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange379Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange379Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange379 {R J : Nat}
    (hR : 379 ≤ R ∧ R < 380) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange379Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange379Keys erdos1011PriceS9A6L5EdgeRange379Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange379
