import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange359Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange359Table : List Erdos1011PriceWitness := [
  ⟨359, 1, 8, 8, 48⟩,
  ⟨359, 2, 8, 8, 48⟩,
  ⟨359, 4, 8, 6, 48⟩,
  ⟨359, 5, 6, 8, 80⟩,
  ⟨359, 32, 8, 6, 48⟩,
  ⟨359, 33, 6, 8, 80⟩,
  ⟨359, 34, 6, 8, 80⟩,
  ⟨359, 36, 6, 8, 80⟩,
  ⟨359, 37, 6, 8, 96⟩,
  ⟨359, 64, 8, 8, 48⟩,
  ⟨359, 66, 6, 8, 80⟩,
  ⟨359, 68, 6, 8, 80⟩,
  ⟨359, 256, 8, 8, 48⟩,
  ⟨359, 257, 6, 8, 80⟩,
  ⟨359, 258, 6, 8, 80⟩,
  ⟨359, 260, 6, 8, 80⟩,
  ⟨359, 261, 6, 10, 96⟩,
  ⟨359, 288, 6, 8, 80⟩,
  ⟨359, 289, 6, 10, 96⟩,
  ⟨359, 290, 6, 10, 96⟩,
  ⟨359, 292, 6, 8, 96⟩,
  ⟨359, 293, 6, 10, 102⟩,
  ⟨359, 320, 6, 8, 80⟩,
  ⟨359, 322, 6, 10, 96⟩,
  ⟨359, 324, 6, 10, 96⟩,
  ⟨360, 8, 10, 8, 40⟩,
  ⟨360, 32, 10, 8, 42⟩,
  ⟨360, 40, 10, 10, 62⟩,
  ⟨360, 64, 10, 10, 42⟩,
  ⟨360, 72, 10, 10, 62⟩,
  ⟨360, 256, 8, 10, 42⟩,
  ⟨360, 264, 8, 10, 60⟩,
  ⟨360, 288, 8, 10, 60⟩,
  ⟨360, 296, 8, 12, 64⟩,
  ⟨360, 320, 8, 12, 58⟩,
  ⟨360, 328, 8, 12, 62⟩,
  ⟨361, 1, 8, 8, 50⟩,
  ⟨361, 8, 10, 6, 48⟩,
  ⟨361, 9, 8, 8, 74⟩,
  ⟨361, 32, 10, 8, 48⟩,
  ⟨361, 33, 8, 8, 76⟩,
  ⟨361, 40, 8, 8, 76⟩,
  ⟨361, 41, 8, 10, 86⟩,
  ⟨361, 64, 8, 10, 48⟩,
  ⟨361, 72, 8, 10, 74⟩,
  ⟨361, 256, 8, 10, 48⟩,
  ⟨361, 257, 8, 10, 74⟩,
  ⟨361, 264, 8, 10, 74⟩,
  ⟨361, 265, 8, 10, 84⟩,
  ⟨361, 288, 8, 10, 74⟩,
  ⟨361, 289, 8, 10, 86⟩,
  ⟨361, 296, 8, 10, 86⟩,
  ⟨361, 297, 8, 10, 84⟩,
  ⟨361, 320, 8, 10, 74⟩,
  ⟨361, 328, 8, 10, 86⟩,
  ⟨362, 2, 10, 6, 50⟩,
  ⟨362, 8, 10, 6, 50⟩,
  ⟨362, 10, 10, 8, 78⟩,
  ⟨362, 32, 10, 8, 52⟩,
  ⟨362, 34, 10, 8, 80⟩,
  ⟨362, 40, 10, 8, 82⟩,
  ⟨362, 42, 10, 8, 92⟩,
  ⟨362, 64, 10, 8, 52⟩,
  ⟨362, 66, 10, 8, 82⟩,
  ⟨362, 72, 10, 8, 80⟩,
  ⟨362, 74, 10, 8, 92⟩,
  ⟨362, 256, 8, 10, 48⟩,
  ⟨362, 258, 8, 10, 74⟩,
  ⟨362, 264, 8, 10, 74⟩,
  ⟨362, 266, 8, 10, 84⟩,
  ⟨362, 288, 8, 10, 74⟩,
  ⟨362, 290, 6, 10, 84⟩,
  ⟨362, 296, 6, 10, 86⟩,
  ⟨362, 298, 8, 10, 82⟩,
  ⟨362, 320, 8, 10, 74⟩,
  ⟨362, 322, 6, 10, 86⟩,
  ⟨362, 328, 6, 10, 84⟩,
  ⟨362, 330, 8, 10, 82⟩]

theorem erdos1011PriceS10A6L7EdgeRange359Keys : erdos1011PriceS10A6L7EdgeRange359Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange359Domain 359 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange359Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange359Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange359 {R J : Nat}
    (hR : 359 ≤ R ∧ R < 363) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange359Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange359Keys erdos1011PriceS10A6L7EdgeRange359Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange359
