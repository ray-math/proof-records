import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange335Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange335Table : List Erdos1011PriceWitness := [
  ⟨335, 1, 8, 8, 48⟩,
  ⟨335, 2, 8, 8, 48⟩,
  ⟨335, 4, 8, 8, 48⟩,
  ⟨335, 5, 6, 8, 80⟩,
  ⟨335, 8, 8, 6, 48⟩,
  ⟨335, 9, 6, 8, 80⟩,
  ⟨335, 10, 6, 8, 80⟩,
  ⟨335, 64, 8, 6, 48⟩,
  ⟨335, 66, 6, 8, 80⟩,
  ⟨335, 68, 6, 8, 80⟩,
  ⟨335, 72, 6, 8, 80⟩,
  ⟨335, 74, 6, 8, 96⟩,
  ⟨335, 256, 8, 8, 48⟩,
  ⟨335, 257, 6, 8, 80⟩,
  ⟨335, 258, 6, 8, 80⟩,
  ⟨335, 260, 6, 8, 80⟩,
  ⟨335, 261, 6, 10, 96⟩,
  ⟨335, 264, 6, 8, 80⟩,
  ⟨335, 265, 6, 10, 96⟩,
  ⟨335, 266, 6, 10, 96⟩,
  ⟨335, 320, 6, 8, 80⟩,
  ⟨335, 322, 6, 10, 96⟩,
  ⟨335, 324, 6, 10, 96⟩,
  ⟨335, 328, 6, 8, 96⟩,
  ⟨335, 330, 6, 10, 102⟩,
  ⟨336, 16, 10, 8, 36⟩,
  ⟨336, 64, 10, 8, 36⟩,
  ⟨336, 80, 10, 10, 46⟩,
  ⟨336, 256, 8, 12, 32⟩,
  ⟨336, 272, 8, 12, 42⟩,
  ⟨336, 320, 8, 12, 42⟩,
  ⟨336, 336, 0, 12, 36⟩,
  ⟨337, 1, 10, 10, 42⟩,
  ⟨337, 16, 10, 8, 40⟩,
  ⟨337, 17, 10, 10, 62⟩,
  ⟨337, 64, 10, 8, 42⟩,
  ⟨337, 80, 10, 10, 62⟩,
  ⟨337, 256, 8, 10, 42⟩,
  ⟨337, 257, 8, 12, 58⟩,
  ⟨337, 272, 8, 10, 60⟩,
  ⟨337, 273, 8, 12, 62⟩,
  ⟨337, 320, 8, 10, 60⟩,
  ⟨337, 336, 8, 12, 64⟩,
  ⟨338, 2, 10, 8, 44⟩,
  ⟨338, 16, 10, 8, 44⟩,
  ⟨338, 18, 10, 8, 64⟩,
  ⟨338, 64, 10, 8, 42⟩,
  ⟨338, 66, 10, 8, 64⟩,
  ⟨338, 80, 10, 8, 64⟩,
  ⟨338, 82, 10, 10, 64⟩,
  ⟨338, 256, 8, 12, 40⟩,
  ⟨338, 258, 8, 12, 58⟩,
  ⟨338, 272, 8, 12, 58⟩,
  ⟨338, 274, 6, 12, 58⟩,
  ⟨338, 320, 8, 10, 60⟩,
  ⟨338, 322, 8, 12, 62⟩,
  ⟨338, 336, 8, 12, 62⟩,
  ⟨338, 338, 0, 12, 48⟩,
  ⟨339, 1, 8, 10, 48⟩,
  ⟨339, 2, 8, 8, 50⟩,
  ⟨339, 16, 10, 6, 48⟩,
  ⟨339, 17, 8, 10, 74⟩,
  ⟨339, 18, 8, 8, 74⟩,
  ⟨339, 64, 10, 8, 48⟩,
  ⟨339, 66, 8, 8, 76⟩,
  ⟨339, 80, 8, 8, 76⟩,
  ⟨339, 82, 8, 10, 86⟩,
  ⟨339, 256, 8, 10, 48⟩,
  ⟨339, 257, 8, 10, 74⟩,
  ⟨339, 258, 8, 10, 74⟩,
  ⟨339, 272, 8, 10, 74⟩,
  ⟨339, 273, 8, 10, 86⟩,
  ⟨339, 274, 8, 10, 84⟩,
  ⟨339, 320, 8, 10, 74⟩,
  ⟨339, 322, 8, 10, 86⟩,
  ⟨339, 336, 8, 10, 86⟩,
  ⟨339, 338, 8, 10, 84⟩]

theorem erdos1011PriceS10A6L7EdgeRange335Keys : erdos1011PriceS10A6L7EdgeRange335Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange335Domain 335 5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange335Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange335Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange335 {R J : Nat}
    (hR : 335 ≤ R ∧ R < 340) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange335Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange335Keys erdos1011PriceS10A6L7EdgeRange335Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange335
