import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange343Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange343Table : List Erdos1011PriceWitness := [
  ⟨343, 1, 8, 8, 54⟩,
  ⟨343, 2, 8, 8, 54⟩,
  ⟨343, 4, 8, 6, 54⟩,
  ⟨343, 5, 8, 8, 88⟩,
  ⟨343, 16, 8, 4, 52⟩,
  ⟨343, 17, 8, 8, 86⟩,
  ⟨343, 18, 8, 8, 86⟩,
  ⟨343, 20, 8, 6, 86⟩,
  ⟨343, 21, 8, 8, 106⟩,
  ⟨343, 64, 8, 6, 54⟩,
  ⟨343, 66, 8, 8, 88⟩,
  ⟨343, 68, 8, 8, 86⟩,
  ⟨343, 80, 8, 6, 86⟩,
  ⟨343, 82, 8, 8, 106⟩,
  ⟨343, 84, 8, 8, 104⟩,
  ⟨343, 256, 8, 8, 54⟩,
  ⟨343, 257, 6, 10, 86⟩,
  ⟨343, 258, 6, 10, 86⟩,
  ⟨343, 260, 8, 8, 88⟩,
  ⟨343, 261, 6, 10, 102⟩,
  ⟨343, 272, 8, 8, 86⟩,
  ⟨343, 273, 6, 10, 102⟩,
  ⟨343, 274, 6, 10, 102⟩,
  ⟨343, 276, 8, 8, 106⟩,
  ⟨343, 277, 6, 10, 108⟩,
  ⟨343, 320, 8, 8, 88⟩,
  ⟨343, 322, 6, 10, 102⟩,
  ⟨343, 324, 8, 10, 106⟩,
  ⟨343, 336, 8, 8, 106⟩,
  ⟨343, 338, 6, 10, 108⟩,
  ⟨343, 340, 8, 10, 110⟩,
  ⟨344, 8, 10, 10, 42⟩,
  ⟨344, 16, 10, 8, 42⟩,
  ⟨344, 64, 10, 8, 40⟩,
  ⟨344, 72, 10, 10, 62⟩,
  ⟨344, 80, 10, 10, 62⟩,
  ⟨344, 256, 8, 10, 42⟩,
  ⟨344, 264, 8, 12, 58⟩,
  ⟨344, 272, 8, 10, 60⟩,
  ⟨344, 320, 8, 10, 60⟩,
  ⟨344, 328, 8, 12, 62⟩,
  ⟨344, 336, 8, 12, 64⟩,
  ⟨345, 1, 8, 8, 48⟩,
  ⟨345, 8, 8, 8, 48⟩,
  ⟨345, 9, 8, 10, 72⟩,
  ⟨345, 16, 8, 8, 48⟩,
  ⟨345, 17, 8, 8, 74⟩,
  ⟨345, 64, 8, 8, 48⟩,
  ⟨345, 72, 8, 8, 74⟩,
  ⟨345, 80, 8, 8, 76⟩,
  ⟨345, 256, 8, 10, 46⟩,
  ⟨345, 257, 8, 10, 72⟩,
  ⟨345, 264, 8, 10, 72⟩,
  ⟨345, 265, 6, 10, 80⟩,
  ⟨345, 272, 8, 10, 72⟩,
  ⟨345, 273, 8, 10, 84⟩,
  ⟨345, 320, 8, 10, 72⟩,
  ⟨345, 328, 8, 10, 84⟩,
  ⟨345, 336, 8, 10, 86⟩]

theorem erdos1011PriceS10A6L7EdgeRange343Keys : erdos1011PriceS10A6L7EdgeRange343Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange343Domain 343 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange343Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange343Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange343 {R J : Nat}
    (hR : 343 ≤ R ∧ R < 346) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange343Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange343Keys erdos1011PriceS10A6L7EdgeRange343Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange343
