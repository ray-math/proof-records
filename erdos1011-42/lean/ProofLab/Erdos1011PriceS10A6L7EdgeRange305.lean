import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange305Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange305Table : List Erdos1011PriceWitness := [
  ⟨305, 1, 10, 8, 40⟩,
  ⟨305, 16, 10, 10, 42⟩,
  ⟨305, 17, 10, 10, 62⟩,
  ⟨305, 32, 10, 8, 42⟩,
  ⟨305, 33, 10, 10, 62⟩,
  ⟨305, 256, 8, 10, 42⟩,
  ⟨305, 257, 8, 10, 60⟩,
  ⟨305, 272, 8, 12, 58⟩,
  ⟨305, 273, 8, 12, 62⟩,
  ⟨305, 288, 8, 10, 60⟩,
  ⟨305, 289, 8, 12, 64⟩,
  ⟨306, 2, 10, 8, 40⟩,
  ⟨306, 16, 10, 10, 40⟩,
  ⟨306, 18, 10, 10, 60⟩,
  ⟨306, 32, 10, 10, 40⟩,
  ⟨306, 34, 10, 10, 60⟩,
  ⟨306, 256, 10, 10, 40⟩,
  ⟨306, 258, 8, 10, 62⟩,
  ⟨306, 272, 8, 10, 62⟩,
  ⟨306, 274, 8, 12, 64⟩,
  ⟨306, 288, 8, 10, 62⟩,
  ⟨306, 290, 8, 12, 64⟩,
  ⟨307, 1, 8, 8, 48⟩,
  ⟨307, 2, 8, 8, 48⟩,
  ⟨307, 16, 8, 8, 48⟩,
  ⟨307, 17, 8, 8, 74⟩,
  ⟨307, 18, 8, 10, 72⟩,
  ⟨307, 32, 8, 8, 48⟩,
  ⟨307, 33, 8, 8, 76⟩,
  ⟨307, 34, 8, 8, 74⟩,
  ⟨307, 256, 8, 10, 46⟩,
  ⟨307, 257, 8, 10, 72⟩,
  ⟨307, 258, 8, 10, 72⟩,
  ⟨307, 272, 8, 10, 72⟩,
  ⟨307, 273, 8, 10, 84⟩,
  ⟨307, 274, 6, 10, 80⟩,
  ⟨307, 288, 8, 10, 72⟩,
  ⟨307, 289, 8, 10, 86⟩,
  ⟨307, 290, 8, 10, 84⟩,
  ⟨308, 4, 10, 8, 40⟩,
  ⟨308, 16, 10, 8, 42⟩,
  ⟨308, 20, 10, 10, 62⟩,
  ⟨308, 32, 10, 10, 42⟩,
  ⟨308, 36, 10, 10, 62⟩,
  ⟨308, 256, 8, 10, 42⟩,
  ⟨308, 260, 8, 10, 60⟩,
  ⟨308, 272, 8, 10, 60⟩,
  ⟨308, 276, 8, 12, 64⟩,
  ⟨308, 288, 8, 12, 58⟩,
  ⟨308, 292, 8, 12, 62⟩,
  ⟨309, 1, 10, 6, 50⟩,
  ⟨309, 4, 10, 6, 50⟩,
  ⟨309, 5, 10, 8, 78⟩,
  ⟨309, 16, 10, 8, 52⟩,
  ⟨309, 17, 10, 8, 80⟩,
  ⟨309, 20, 10, 8, 82⟩,
  ⟨309, 21, 10, 8, 92⟩,
  ⟨309, 32, 10, 8, 52⟩,
  ⟨309, 33, 10, 8, 82⟩,
  ⟨309, 36, 10, 8, 80⟩,
  ⟨309, 37, 10, 8, 92⟩,
  ⟨309, 256, 8, 10, 48⟩,
  ⟨309, 257, 8, 10, 74⟩,
  ⟨309, 260, 8, 10, 74⟩,
  ⟨309, 261, 8, 10, 84⟩,
  ⟨309, 272, 8, 10, 74⟩,
  ⟨309, 273, 6, 10, 84⟩,
  ⟨309, 276, 6, 10, 86⟩,
  ⟨309, 277, 8, 10, 82⟩,
  ⟨309, 288, 8, 10, 74⟩,
  ⟨309, 289, 6, 10, 86⟩,
  ⟨309, 292, 6, 10, 84⟩,
  ⟨309, 293, 8, 10, 82⟩]

theorem erdos1011PriceS10A6L7EdgeRange305Keys : erdos1011PriceS10A6L7EdgeRange305Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange305Domain 305 5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange305Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange305Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange305 {R J : Nat}
    (hR : 305 ≤ R ∧ R < 310) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange305Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange305Keys erdos1011PriceS10A6L7EdgeRange305Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange305
