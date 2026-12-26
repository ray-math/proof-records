import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange443Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange443Table : List Erdos1011PriceWitness := [
  ⟨443, 1, 4, 4, 38⟩,
  ⟨443, 2, 4, 2, 38⟩,
  ⟨443, 8, 4, 2, 38⟩,
  ⟨443, 9, 4, 4, 60⟩,
  ⟨443, 10, 4, 4, 60⟩,
  ⟨443, 16, 4, 4, 38⟩,
  ⟨443, 18, 4, 4, 60⟩,
  ⟨443, 32, 4, 4, 38⟩,
  ⟨443, 33, 4, 6, 60⟩,
  ⟨443, 34, 4, 4, 60⟩,
  ⟨443, 40, 4, 4, 60⟩,
  ⟨443, 41, 4, 6, 76⟩,
  ⟨443, 42, 4, 6, 76⟩,
  ⟨443, 48, 4, 6, 60⟩,
  ⟨443, 50, 4, 6, 76⟩,
  ⟨443, 128, 4, 4, 38⟩,
  ⟨443, 129, 4, 6, 60⟩,
  ⟨443, 130, 4, 4, 60⟩,
  ⟨443, 136, 4, 4, 60⟩,
  ⟨443, 137, 4, 6, 76⟩,
  ⟨443, 138, 4, 6, 76⟩,
  ⟨443, 144, 4, 6, 60⟩,
  ⟨443, 146, 4, 6, 76⟩,
  ⟨443, 160, 4, 6, 60⟩,
  ⟨443, 161, 3, 8, 77⟩,
  ⟨443, 162, 4, 6, 76⟩,
  ⟨443, 168, 4, 6, 76⟩,
  ⟨443, 169, 3, 8, 87⟩,
  ⟨443, 170, 4, 8, 88⟩,
  ⟨443, 176, 3, 8, 77⟩,
  ⟨443, 178, 3, 8, 87⟩,
  ⟨443, 256, 4, 4, 38⟩,
  ⟨443, 257, 4, 6, 60⟩,
  ⟨443, 258, 4, 4, 60⟩,
  ⟨443, 264, 4, 4, 60⟩,
  ⟨443, 265, 4, 6, 76⟩,
  ⟨443, 266, 4, 6, 76⟩,
  ⟨443, 272, 4, 6, 60⟩,
  ⟨443, 274, 4, 6, 76⟩,
  ⟨443, 288, 4, 6, 60⟩,
  ⟨443, 289, 3, 8, 77⟩,
  ⟨443, 290, 4, 6, 76⟩,
  ⟨443, 296, 4, 6, 76⟩,
  ⟨443, 297, 3, 8, 87⟩,
  ⟨443, 298, 4, 8, 88⟩,
  ⟨443, 304, 3, 8, 77⟩,
  ⟨443, 306, 3, 8, 87⟩,
  ⟨443, 384, 4, 6, 60⟩,
  ⟨443, 385, 3, 8, 77⟩,
  ⟨443, 386, 4, 6, 76⟩,
  ⟨443, 392, 4, 6, 76⟩,
  ⟨443, 393, 3, 8, 87⟩,
  ⟨443, 394, 4, 8, 88⟩,
  ⟨443, 400, 3, 8, 77⟩,
  ⟨443, 402, 3, 8, 87⟩,
  ⟨443, 416, 3, 8, 76⟩,
  ⟨443, 417, 2, 10, 82⟩,
  ⟨443, 418, 2, 10, 84⟩,
  ⟨443, 424, 2, 10, 84⟩,
  ⟨443, 425, 2, 10, 86⟩,
  ⟨443, 426, 2, 10, 88⟩,
  ⟨443, 432, 2, 10, 82⟩,
  ⟨443, 434, 2, 10, 86⟩]

theorem erdos1011PriceS9A6L5EdgeRange443Keys : erdos1011PriceS9A6L5EdgeRange443Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange443Domain 443 1 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange443Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange443Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange443 {R J : Nat}
    (hR : 443 ≤ R ∧ R < 444) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange443Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange443Keys erdos1011PriceS9A6L5EdgeRange443Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange443
