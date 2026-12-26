import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange363Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange363Table : List Erdos1011PriceWitness := [
  ⟨363, 1, 8, 8, 54⟩,
  ⟨363, 2, 8, 6, 54⟩,
  ⟨363, 8, 8, 4, 52⟩,
  ⟨363, 9, 8, 8, 86⟩,
  ⟨363, 10, 8, 6, 86⟩,
  ⟨363, 32, 8, 6, 54⟩,
  ⟨363, 33, 8, 8, 88⟩,
  ⟨363, 34, 8, 8, 86⟩,
  ⟨363, 40, 8, 6, 86⟩,
  ⟨363, 41, 8, 8, 106⟩,
  ⟨363, 42, 8, 8, 104⟩,
  ⟨363, 64, 8, 8, 54⟩,
  ⟨363, 66, 8, 8, 88⟩,
  ⟨363, 72, 8, 8, 86⟩,
  ⟨363, 74, 8, 8, 106⟩,
  ⟨363, 256, 8, 8, 54⟩,
  ⟨363, 257, 6, 10, 86⟩,
  ⟨363, 258, 8, 8, 88⟩,
  ⟨363, 264, 8, 8, 86⟩,
  ⟨363, 265, 6, 10, 102⟩,
  ⟨363, 266, 8, 8, 106⟩,
  ⟨363, 288, 8, 8, 88⟩,
  ⟨363, 289, 6, 10, 102⟩,
  ⟨363, 290, 8, 10, 106⟩,
  ⟨363, 296, 8, 8, 106⟩,
  ⟨363, 297, 6, 10, 108⟩,
  ⟨363, 298, 8, 10, 110⟩,
  ⟨363, 320, 6, 10, 86⟩,
  ⟨363, 322, 6, 10, 102⟩,
  ⟨363, 328, 6, 10, 102⟩,
  ⟨363, 330, 6, 10, 108⟩,
  ⟨364, 4, 8, 8, 48⟩,
  ⟨364, 8, 8, 8, 48⟩,
  ⟨364, 32, 8, 8, 48⟩,
  ⟨364, 36, 8, 8, 74⟩,
  ⟨364, 40, 8, 8, 76⟩,
  ⟨364, 64, 8, 8, 48⟩,
  ⟨364, 68, 8, 10, 72⟩,
  ⟨364, 72, 8, 8, 74⟩,
  ⟨364, 256, 8, 10, 46⟩,
  ⟨364, 260, 8, 10, 72⟩,
  ⟨364, 264, 8, 10, 72⟩,
  ⟨364, 288, 8, 10, 72⟩,
  ⟨364, 292, 8, 10, 84⟩,
  ⟨364, 296, 8, 10, 86⟩,
  ⟨364, 320, 8, 10, 72⟩,
  ⟨364, 324, 6, 10, 80⟩,
  ⟨364, 328, 8, 10, 84⟩,
  ⟨365, 1, 8, 6, 52⟩,
  ⟨365, 4, 8, 6, 52⟩,
  ⟨365, 5, 8, 8, 86⟩,
  ⟨365, 8, 8, 6, 52⟩,
  ⟨365, 9, 8, 8, 84⟩,
  ⟨365, 32, 8, 6, 52⟩,
  ⟨365, 33, 8, 8, 84⟩,
  ⟨365, 36, 8, 8, 84⟩,
  ⟨365, 37, 8, 8, 104⟩,
  ⟨365, 40, 8, 8, 86⟩,
  ⟨365, 41, 8, 8, 104⟩,
  ⟨365, 64, 8, 8, 52⟩,
  ⟨365, 68, 6, 8, 86⟩,
  ⟨365, 72, 6, 8, 86⟩,
  ⟨365, 256, 8, 8, 52⟩,
  ⟨365, 257, 6, 8, 86⟩,
  ⟨365, 260, 6, 8, 86⟩,
  ⟨365, 261, 6, 10, 102⟩,
  ⟨365, 264, 6, 8, 86⟩,
  ⟨365, 265, 6, 10, 100⟩,
  ⟨365, 288, 6, 8, 86⟩,
  ⟨365, 289, 6, 10, 100⟩,
  ⟨365, 292, 6, 10, 100⟩,
  ⟨365, 293, 6, 10, 106⟩,
  ⟨365, 296, 6, 10, 102⟩,
  ⟨365, 297, 6, 10, 106⟩,
  ⟨365, 320, 6, 10, 78⟩,
  ⟨365, 324, 6, 10, 94⟩,
  ⟨365, 328, 6, 10, 94⟩]

theorem erdos1011PriceS10A6L7EdgeRange363Keys : erdos1011PriceS10A6L7EdgeRange363Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange363Domain 363 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange363Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange363Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange363 {R J : Nat}
    (hR : 363 ≤ R ∧ R < 366) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange363Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange363Keys erdos1011PriceS10A6L7EdgeRange363Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange363
