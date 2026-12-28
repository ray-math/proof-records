import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange489Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange489Table : List Erdos1011PriceWitness := [
  ⟨489, 1, 8, 6, 48⟩,
  ⟨489, 8, 8, 4, 46⟩,
  ⟨489, 9, 6, 6, 74⟩,
  ⟨489, 32, 8, 6, 46⟩,
  ⟨489, 33, 6, 6, 76⟩,
  ⟨489, 40, 6, 6, 76⟩,
  ⟨489, 41, 6, 8, 90⟩,
  ⟨489, 64, 6, 8, 48⟩,
  ⟨489, 72, 6, 8, 74⟩,
  ⟨489, 128, 6, 8, 48⟩,
  ⟨489, 129, 6, 8, 74⟩,
  ⟨489, 136, 6, 8, 74⟩,
  ⟨489, 137, 6, 8, 88⟩,
  ⟨489, 160, 6, 8, 74⟩,
  ⟨489, 161, 6, 8, 90⟩,
  ⟨489, 168, 6, 8, 90⟩,
  ⟨489, 169, 6, 8, 96⟩,
  ⟨489, 192, 6, 8, 74⟩,
  ⟨489, 200, 6, 8, 90⟩,
  ⟨489, 256, 6, 8, 48⟩,
  ⟨489, 257, 6, 8, 74⟩,
  ⟨489, 264, 6, 8, 74⟩,
  ⟨489, 265, 6, 8, 88⟩,
  ⟨489, 288, 6, 8, 74⟩,
  ⟨489, 289, 6, 8, 90⟩,
  ⟨489, 296, 6, 8, 90⟩,
  ⟨489, 297, 6, 8, 96⟩,
  ⟨489, 320, 6, 8, 74⟩,
  ⟨489, 328, 6, 8, 90⟩,
  ⟨489, 384, 6, 8, 74⟩,
  ⟨489, 385, 6, 10, 90⟩,
  ⟨489, 392, 6, 8, 90⟩,
  ⟨489, 393, 6, 10, 94⟩,
  ⟨489, 416, 6, 10, 90⟩,
  ⟨489, 417, 4, 10, 96⟩,
  ⟨489, 424, 6, 10, 96⟩,
  ⟨489, 425, 6, 10, 92⟩,
  ⟨489, 448, 4, 10, 86⟩,
  ⟨489, 456, 4, 10, 92⟩]

theorem erdos1011PriceS10A6L7EdgeRange489Keys : erdos1011PriceS10A6L7EdgeRange489Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange489Domain 489 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange489Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange489Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange489 {R J : Nat}
    (hR : 489 ≤ R ∧ R < 490) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange489Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange489Keys erdos1011PriceS10A6L7EdgeRange489Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange489
