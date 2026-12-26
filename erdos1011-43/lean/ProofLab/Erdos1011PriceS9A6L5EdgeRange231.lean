import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange231Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange231Table : List Erdos1011PriceWitness := [
  ⟨231, 1, 6, 4, 36⟩,
  ⟨231, 2, 6, 6, 36⟩,
  ⟨231, 4, 6, 4, 36⟩,
  ⟨231, 5, 4, 6, 60⟩,
  ⟨231, 32, 6, 6, 36⟩,
  ⟨231, 33, 4, 6, 60⟩,
  ⟨231, 34, 4, 6, 60⟩,
  ⟨231, 36, 4, 6, 60⟩,
  ⟨231, 37, 4, 6, 72⟩,
  ⟨231, 64, 6, 6, 36⟩,
  ⟨231, 65, 4, 6, 60⟩,
  ⟨231, 66, 4, 6, 60⟩,
  ⟨231, 68, 4, 6, 60⟩,
  ⟨231, 69, 4, 6, 72⟩,
  ⟨231, 96, 4, 6, 60⟩,
  ⟨231, 97, 4, 8, 72⟩,
  ⟨231, 98, 4, 8, 72⟩,
  ⟨231, 100, 4, 8, 72⟩,
  ⟨231, 101, 4, 8, 78⟩,
  ⟨231, 128, 6, 6, 36⟩,
  ⟨231, 129, 4, 6, 60⟩,
  ⟨231, 130, 4, 6, 60⟩,
  ⟨231, 132, 4, 6, 60⟩,
  ⟨231, 133, 4, 6, 72⟩,
  ⟨231, 160, 4, 6, 60⟩,
  ⟨231, 161, 4, 8, 72⟩,
  ⟨231, 162, 4, 8, 72⟩,
  ⟨231, 164, 4, 8, 72⟩,
  ⟨231, 165, 4, 8, 78⟩,
  ⟨231, 192, 4, 6, 60⟩,
  ⟨231, 193, 4, 8, 72⟩,
  ⟨231, 194, 4, 8, 72⟩,
  ⟨231, 196, 4, 8, 72⟩,
  ⟨231, 197, 4, 8, 78⟩,
  ⟨231, 224, 4, 8, 72⟩,
  ⟨231, 225, 2, 10, 80⟩,
  ⟨231, 226, 2, 10, 78⟩,
  ⟨231, 228, 2, 10, 80⟩,
  ⟨231, 229, 2, 10, 80⟩,
  ⟨232, 8, 8, 6, 30⟩,
  ⟨232, 32, 8, 8, 32⟩,
  ⟨232, 40, 8, 8, 48⟩,
  ⟨232, 64, 8, 8, 32⟩,
  ⟨232, 72, 8, 8, 48⟩,
  ⟨232, 96, 6, 10, 50⟩,
  ⟨232, 104, 6, 10, 54⟩,
  ⟨232, 128, 8, 8, 32⟩,
  ⟨232, 136, 8, 8, 48⟩,
  ⟨232, 160, 6, 10, 50⟩,
  ⟨232, 168, 6, 10, 54⟩,
  ⟨232, 192, 6, 10, 50⟩,
  ⟨232, 200, 6, 10, 54⟩,
  ⟨232, 224, 4, 10, 52⟩,
  ⟨232, 232, 0, 12, 48⟩]

theorem erdos1011PriceS9A6L5EdgeRange231Keys : erdos1011PriceS9A6L5EdgeRange231Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange231Domain 231 2 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange231Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange231Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange231 {R J : Nat}
    (hR : 231 ≤ R ∧ R < 233) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange231Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange231Keys erdos1011PriceS9A6L5EdgeRange231Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange231
