import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange430Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange430Table : List Erdos1011PriceWitness := [
  ⟨430, 2, 6, 4, 36⟩,
  ⟨430, 4, 6, 6, 36⟩,
  ⟨430, 8, 6, 4, 36⟩,
  ⟨430, 10, 4, 6, 60⟩,
  ⟨430, 32, 6, 6, 36⟩,
  ⟨430, 34, 4, 6, 60⟩,
  ⟨430, 36, 4, 6, 60⟩,
  ⟨430, 40, 4, 6, 60⟩,
  ⟨430, 42, 4, 6, 72⟩,
  ⟨430, 128, 6, 6, 36⟩,
  ⟨430, 130, 4, 6, 60⟩,
  ⟨430, 132, 4, 6, 60⟩,
  ⟨430, 136, 4, 6, 60⟩,
  ⟨430, 138, 4, 6, 72⟩,
  ⟨430, 160, 4, 6, 60⟩,
  ⟨430, 162, 4, 8, 72⟩,
  ⟨430, 164, 4, 8, 72⟩,
  ⟨430, 168, 4, 8, 72⟩,
  ⟨430, 170, 4, 8, 78⟩,
  ⟨430, 256, 6, 6, 36⟩,
  ⟨430, 258, 4, 6, 60⟩,
  ⟨430, 260, 4, 6, 60⟩,
  ⟨430, 264, 4, 6, 60⟩,
  ⟨430, 266, 4, 6, 72⟩,
  ⟨430, 288, 4, 6, 60⟩,
  ⟨430, 290, 4, 8, 72⟩,
  ⟨430, 292, 4, 8, 72⟩,
  ⟨430, 296, 4, 8, 72⟩,
  ⟨430, 298, 4, 8, 78⟩,
  ⟨430, 384, 4, 6, 60⟩,
  ⟨430, 386, 4, 8, 72⟩,
  ⟨430, 388, 4, 8, 72⟩,
  ⟨430, 392, 4, 8, 72⟩,
  ⟨430, 394, 4, 8, 78⟩,
  ⟨430, 416, 4, 8, 72⟩,
  ⟨430, 418, 2, 10, 80⟩,
  ⟨430, 420, 2, 10, 78⟩,
  ⟨430, 424, 2, 10, 80⟩,
  ⟨430, 426, 2, 10, 80⟩]

theorem erdos1011PriceS9A6L5EdgeRange430Keys : erdos1011PriceS9A6L5EdgeRange430Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange430Domain 430 1 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange430Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange430Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange430 {R J : Nat}
    (hR : 430 ≤ R ∧ R < 431) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange430Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange430Keys erdos1011PriceS9A6L5EdgeRange430Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange430
