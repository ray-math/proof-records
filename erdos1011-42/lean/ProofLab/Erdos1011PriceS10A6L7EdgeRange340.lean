import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange340Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange340Table : List Erdos1011PriceWitness := [
  ⟨340, 4, 10, 8, 44⟩,
  ⟨340, 16, 10, 8, 42⟩,
  ⟨340, 20, 10, 8, 64⟩,
  ⟨340, 64, 10, 8, 44⟩,
  ⟨340, 68, 10, 8, 64⟩,
  ⟨340, 80, 10, 8, 64⟩,
  ⟨340, 84, 10, 10, 64⟩,
  ⟨340, 256, 8, 12, 40⟩,
  ⟨340, 260, 8, 12, 58⟩,
  ⟨340, 272, 8, 10, 60⟩,
  ⟨340, 276, 8, 12, 62⟩,
  ⟨340, 320, 8, 12, 58⟩,
  ⟨340, 324, 6, 12, 58⟩,
  ⟨340, 336, 8, 12, 62⟩,
  ⟨340, 340, 0, 12, 48⟩,
  ⟨341, 1, 10, 8, 52⟩,
  ⟨341, 4, 10, 6, 50⟩,
  ⟨341, 5, 10, 8, 82⟩,
  ⟨341, 16, 10, 6, 50⟩,
  ⟨341, 17, 10, 8, 80⟩,
  ⟨341, 20, 10, 8, 78⟩,
  ⟨341, 21, 10, 8, 92⟩,
  ⟨341, 64, 10, 8, 52⟩,
  ⟨341, 68, 10, 8, 80⟩,
  ⟨341, 80, 10, 8, 82⟩,
  ⟨341, 84, 10, 8, 92⟩,
  ⟨341, 256, 8, 10, 48⟩,
  ⟨341, 257, 8, 10, 74⟩,
  ⟨341, 260, 8, 10, 74⟩,
  ⟨341, 261, 6, 10, 86⟩,
  ⟨341, 272, 8, 10, 74⟩,
  ⟨341, 273, 6, 10, 84⟩,
  ⟨341, 276, 8, 10, 84⟩,
  ⟨341, 277, 8, 10, 82⟩,
  ⟨341, 320, 8, 10, 74⟩,
  ⟨341, 324, 6, 10, 84⟩,
  ⟨341, 336, 6, 10, 86⟩,
  ⟨341, 340, 8, 10, 82⟩,
  ⟨342, 2, 10, 8, 52⟩,
  ⟨342, 4, 10, 8, 52⟩,
  ⟨342, 16, 10, 6, 50⟩,
  ⟨342, 18, 10, 8, 80⟩,
  ⟨342, 20, 10, 8, 82⟩,
  ⟨342, 64, 10, 6, 50⟩,
  ⟨342, 66, 10, 8, 82⟩,
  ⟨342, 68, 10, 8, 80⟩,
  ⟨342, 80, 10, 8, 78⟩,
  ⟨342, 82, 10, 8, 92⟩,
  ⟨342, 84, 10, 8, 92⟩,
  ⟨342, 256, 8, 10, 48⟩,
  ⟨342, 258, 8, 10, 74⟩,
  ⟨342, 260, 8, 10, 74⟩,
  ⟨342, 272, 8, 10, 74⟩,
  ⟨342, 274, 6, 10, 84⟩,
  ⟨342, 276, 6, 10, 86⟩,
  ⟨342, 320, 8, 10, 74⟩,
  ⟨342, 322, 6, 10, 86⟩,
  ⟨342, 324, 6, 10, 84⟩,
  ⟨342, 336, 8, 10, 84⟩,
  ⟨342, 338, 8, 10, 82⟩,
  ⟨342, 340, 8, 10, 82⟩]

theorem erdos1011PriceS10A6L7EdgeRange340Keys : erdos1011PriceS10A6L7EdgeRange340Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange340Domain 340 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange340Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange340Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange340 {R J : Nat}
    (hR : 340 ≤ R ∧ R < 343) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange340Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange340Keys erdos1011PriceS10A6L7EdgeRange340Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange340
