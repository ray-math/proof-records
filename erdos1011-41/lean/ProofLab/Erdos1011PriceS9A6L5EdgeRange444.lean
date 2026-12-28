import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange444Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange444Table : List Erdos1011PriceWitness := [
  ⟨444, 4, 6, 4, 36⟩,
  ⟨444, 8, 6, 6, 36⟩,
  ⟨444, 16, 6, 4, 36⟩,
  ⟨444, 20, 4, 6, 60⟩,
  ⟨444, 32, 6, 6, 36⟩,
  ⟨444, 36, 4, 6, 60⟩,
  ⟨444, 40, 4, 6, 60⟩,
  ⟨444, 48, 4, 6, 60⟩,
  ⟨444, 52, 4, 6, 72⟩,
  ⟨444, 128, 6, 6, 36⟩,
  ⟨444, 132, 4, 6, 60⟩,
  ⟨444, 136, 4, 6, 60⟩,
  ⟨444, 144, 4, 6, 60⟩,
  ⟨444, 148, 4, 6, 72⟩,
  ⟨444, 160, 4, 6, 60⟩,
  ⟨444, 164, 4, 8, 72⟩,
  ⟨444, 168, 4, 8, 72⟩,
  ⟨444, 176, 4, 8, 72⟩,
  ⟨444, 180, 4, 8, 78⟩,
  ⟨444, 256, 6, 6, 36⟩,
  ⟨444, 260, 4, 6, 60⟩,
  ⟨444, 264, 4, 6, 60⟩,
  ⟨444, 272, 4, 6, 60⟩,
  ⟨444, 276, 4, 6, 72⟩,
  ⟨444, 288, 4, 6, 60⟩,
  ⟨444, 292, 4, 8, 72⟩,
  ⟨444, 296, 4, 8, 72⟩,
  ⟨444, 304, 4, 8, 72⟩,
  ⟨444, 308, 4, 8, 78⟩,
  ⟨444, 384, 4, 6, 60⟩,
  ⟨444, 388, 4, 8, 72⟩,
  ⟨444, 392, 4, 8, 72⟩,
  ⟨444, 400, 4, 8, 72⟩,
  ⟨444, 404, 4, 8, 78⟩,
  ⟨444, 416, 4, 8, 72⟩,
  ⟨444, 420, 2, 10, 80⟩,
  ⟨444, 424, 2, 10, 78⟩,
  ⟨444, 432, 2, 10, 80⟩,
  ⟨444, 436, 2, 10, 80⟩]

theorem erdos1011PriceS9A6L5EdgeRange444Keys : erdos1011PriceS9A6L5EdgeRange444Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange444Domain 444 1 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange444Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange444Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange444 {R J : Nat}
    (hR : 444 ≤ R ∧ R < 445) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange444Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange444Keys erdos1011PriceS9A6L5EdgeRange444Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange444
