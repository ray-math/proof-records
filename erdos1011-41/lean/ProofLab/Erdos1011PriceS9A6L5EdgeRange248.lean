import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange248Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange248Table : List Erdos1011PriceWitness := [
  ⟨248, 8, 6, 6, 36⟩,
  ⟨248, 16, 6, 6, 36⟩,
  ⟨248, 32, 6, 6, 36⟩,
  ⟨248, 40, 6, 8, 56⟩,
  ⟨248, 48, 6, 8, 56⟩,
  ⟨248, 64, 6, 6, 36⟩,
  ⟨248, 72, 6, 8, 56⟩,
  ⟨248, 80, 6, 8, 56⟩,
  ⟨248, 96, 6, 8, 56⟩,
  ⟨248, 104, 6, 8, 68⟩,
  ⟨248, 112, 6, 8, 68⟩,
  ⟨248, 128, 6, 6, 36⟩,
  ⟨248, 136, 6, 8, 56⟩,
  ⟨248, 144, 6, 8, 56⟩,
  ⟨248, 160, 6, 8, 56⟩,
  ⟨248, 168, 6, 8, 68⟩,
  ⟨248, 176, 6, 8, 68⟩,
  ⟨248, 192, 6, 8, 56⟩,
  ⟨248, 200, 6, 8, 68⟩,
  ⟨248, 208, 6, 8, 68⟩,
  ⟨248, 224, 4, 10, 64⟩,
  ⟨248, 232, 4, 10, 66⟩,
  ⟨248, 240, 4, 10, 66⟩,
  ⟨249, 1, 6, 4, 36⟩,
  ⟨249, 8, 6, 4, 36⟩,
  ⟨249, 9, 4, 6, 60⟩,
  ⟨249, 16, 6, 6, 36⟩,
  ⟨249, 32, 6, 6, 36⟩,
  ⟨249, 33, 4, 6, 60⟩,
  ⟨249, 40, 4, 6, 60⟩,
  ⟨249, 41, 4, 6, 72⟩,
  ⟨249, 48, 4, 6, 60⟩,
  ⟨249, 64, 6, 6, 36⟩,
  ⟨249, 65, 4, 6, 60⟩,
  ⟨249, 72, 4, 6, 60⟩,
  ⟨249, 73, 4, 6, 72⟩,
  ⟨249, 80, 4, 6, 60⟩,
  ⟨249, 96, 4, 6, 60⟩,
  ⟨249, 97, 4, 8, 72⟩,
  ⟨249, 104, 4, 8, 72⟩,
  ⟨249, 105, 4, 8, 78⟩,
  ⟨249, 112, 4, 8, 72⟩,
  ⟨249, 128, 6, 6, 36⟩,
  ⟨249, 129, 4, 6, 60⟩,
  ⟨249, 136, 4, 6, 60⟩,
  ⟨249, 137, 4, 6, 72⟩,
  ⟨249, 144, 4, 6, 60⟩,
  ⟨249, 160, 4, 6, 60⟩,
  ⟨249, 161, 4, 8, 72⟩,
  ⟨249, 168, 4, 8, 72⟩,
  ⟨249, 169, 4, 8, 78⟩,
  ⟨249, 176, 4, 8, 72⟩,
  ⟨249, 192, 4, 6, 60⟩,
  ⟨249, 193, 4, 8, 72⟩,
  ⟨249, 200, 4, 8, 72⟩,
  ⟨249, 201, 4, 8, 78⟩,
  ⟨249, 208, 4, 8, 72⟩,
  ⟨249, 224, 4, 8, 72⟩,
  ⟨249, 225, 2, 10, 80⟩,
  ⟨249, 232, 2, 10, 80⟩,
  ⟨249, 233, 2, 10, 80⟩,
  ⟨249, 240, 2, 10, 78⟩]

theorem erdos1011PriceS9A6L5EdgeRange248Keys : erdos1011PriceS9A6L5EdgeRange248Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange248Domain 248 2 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange248Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange248Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange248 {R J : Nat}
    (hR : 248 ≤ R ∧ R < 250) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange248Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange248Keys erdos1011PriceS9A6L5EdgeRange248Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange248
