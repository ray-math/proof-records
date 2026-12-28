import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange301Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange301Table : List Erdos1011PriceWitness := [
  ⟨301, 1, 10, 6, 50⟩,
  ⟨301, 4, 10, 8, 52⟩,
  ⟨301, 5, 10, 8, 82⟩,
  ⟨301, 8, 10, 8, 52⟩,
  ⟨301, 9, 10, 8, 80⟩,
  ⟨301, 32, 10, 6, 50⟩,
  ⟨301, 33, 10, 8, 78⟩,
  ⟨301, 36, 10, 8, 80⟩,
  ⟨301, 37, 10, 8, 92⟩,
  ⟨301, 40, 10, 8, 82⟩,
  ⟨301, 41, 10, 8, 92⟩,
  ⟨301, 256, 8, 10, 48⟩,
  ⟨301, 257, 8, 10, 74⟩,
  ⟨301, 260, 8, 10, 74⟩,
  ⟨301, 261, 6, 10, 86⟩,
  ⟨301, 264, 8, 10, 74⟩,
  ⟨301, 265, 6, 10, 84⟩,
  ⟨301, 288, 8, 10, 74⟩,
  ⟨301, 289, 8, 10, 84⟩,
  ⟨301, 292, 6, 10, 84⟩,
  ⟨301, 293, 8, 10, 82⟩,
  ⟨301, 296, 6, 10, 86⟩,
  ⟨301, 297, 8, 10, 82⟩,
  ⟨302, 2, 8, 8, 50⟩,
  ⟨302, 4, 8, 10, 48⟩,
  ⟨302, 8, 10, 8, 48⟩,
  ⟨302, 10, 8, 8, 76⟩,
  ⟨302, 32, 10, 6, 48⟩,
  ⟨302, 34, 8, 8, 74⟩,
  ⟨302, 36, 8, 10, 74⟩,
  ⟨302, 40, 8, 8, 76⟩,
  ⟨302, 42, 8, 10, 86⟩,
  ⟨302, 256, 8, 10, 48⟩,
  ⟨302, 258, 8, 10, 74⟩,
  ⟨302, 260, 8, 10, 74⟩,
  ⟨302, 264, 8, 10, 74⟩,
  ⟨302, 266, 8, 10, 86⟩,
  ⟨302, 288, 8, 10, 74⟩,
  ⟨302, 290, 8, 10, 84⟩,
  ⟨302, 292, 8, 10, 86⟩,
  ⟨302, 296, 8, 10, 86⟩,
  ⟨302, 298, 8, 10, 84⟩,
  ⟨303, 1, 8, 6, 54⟩,
  ⟨303, 2, 8, 8, 54⟩,
  ⟨303, 4, 8, 8, 54⟩,
  ⟨303, 5, 8, 8, 88⟩,
  ⟨303, 8, 8, 6, 54⟩,
  ⟨303, 9, 8, 8, 86⟩,
  ⟨303, 10, 8, 8, 88⟩,
  ⟨303, 32, 8, 4, 52⟩,
  ⟨303, 33, 8, 6, 86⟩,
  ⟨303, 34, 8, 8, 86⟩,
  ⟨303, 36, 8, 8, 86⟩,
  ⟨303, 37, 8, 8, 106⟩,
  ⟨303, 40, 8, 6, 86⟩,
  ⟨303, 41, 8, 8, 104⟩,
  ⟨303, 42, 8, 8, 106⟩,
  ⟨303, 256, 8, 8, 54⟩,
  ⟨303, 257, 8, 8, 88⟩,
  ⟨303, 258, 6, 10, 86⟩,
  ⟨303, 260, 6, 10, 86⟩,
  ⟨303, 261, 6, 10, 102⟩,
  ⟨303, 264, 8, 8, 88⟩,
  ⟨303, 265, 8, 10, 106⟩,
  ⟨303, 266, 6, 10, 102⟩,
  ⟨303, 288, 8, 8, 86⟩,
  ⟨303, 289, 8, 8, 106⟩,
  ⟨303, 290, 6, 10, 102⟩,
  ⟨303, 292, 6, 10, 102⟩,
  ⟨303, 293, 6, 10, 108⟩,
  ⟨303, 296, 8, 8, 106⟩,
  ⟨303, 297, 8, 10, 110⟩,
  ⟨303, 298, 6, 10, 108⟩,
  ⟨304, 16, 10, 10, 32⟩,
  ⟨304, 32, 10, 10, 32⟩,
  ⟨304, 256, 10, 10, 32⟩,
  ⟨304, 272, 10, 12, 44⟩,
  ⟨304, 288, 10, 12, 44⟩]

theorem erdos1011PriceS10A6L7EdgeRange301Keys : erdos1011PriceS10A6L7EdgeRange301Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange301Domain 301 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange301Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange301Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange301 {R J : Nat}
    (hR : 301 ≤ R ∧ R < 305) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange301Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange301Keys erdos1011PriceS10A6L7EdgeRange301Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange301
