import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange472Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange472Table : List Erdos1011PriceWitness := [
  ⟨472, 8, 8, 8, 44⟩,
  ⟨472, 16, 8, 6, 44⟩,
  ⟨472, 64, 8, 6, 42⟩,
  ⟨472, 72, 8, 8, 68⟩,
  ⟨472, 80, 8, 8, 68⟩,
  ⟨472, 128, 8, 8, 44⟩,
  ⟨472, 136, 8, 10, 70⟩,
  ⟨472, 144, 8, 8, 70⟩,
  ⟨472, 192, 8, 8, 68⟩,
  ⟨472, 200, 8, 10, 80⟩,
  ⟨472, 208, 8, 10, 80⟩,
  ⟨472, 256, 8, 8, 44⟩,
  ⟨472, 264, 8, 10, 70⟩,
  ⟨472, 272, 8, 8, 70⟩,
  ⟨472, 320, 8, 8, 68⟩,
  ⟨472, 328, 8, 10, 80⟩,
  ⟨472, 336, 8, 10, 80⟩,
  ⟨472, 384, 6, 10, 64⟩,
  ⟨472, 392, 6, 10, 74⟩,
  ⟨472, 400, 6, 10, 74⟩,
  ⟨472, 448, 6, 10, 74⟩,
  ⟨472, 456, 6, 10, 74⟩,
  ⟨472, 464, 6, 10, 76⟩,
  ⟨473, 1, 6, 6, 48⟩,
  ⟨473, 8, 6, 6, 48⟩,
  ⟨473, 9, 6, 8, 72⟩,
  ⟨473, 16, 8, 6, 46⟩,
  ⟨473, 17, 6, 6, 74⟩,
  ⟨473, 64, 8, 6, 46⟩,
  ⟨473, 72, 6, 6, 74⟩,
  ⟨473, 80, 6, 6, 76⟩,
  ⟨473, 128, 6, 8, 46⟩,
  ⟨473, 129, 6, 8, 72⟩,
  ⟨473, 136, 6, 8, 72⟩,
  ⟨473, 137, 6, 8, 88⟩,
  ⟨473, 144, 6, 8, 72⟩,
  ⟨473, 145, 6, 8, 88⟩,
  ⟨473, 192, 6, 8, 72⟩,
  ⟨473, 200, 6, 8, 88⟩,
  ⟨473, 208, 6, 8, 90⟩,
  ⟨473, 256, 6, 8, 46⟩,
  ⟨473, 257, 6, 8, 72⟩,
  ⟨473, 264, 6, 8, 72⟩,
  ⟨473, 265, 6, 8, 88⟩,
  ⟨473, 272, 6, 8, 72⟩,
  ⟨473, 273, 6, 8, 88⟩,
  ⟨473, 320, 6, 8, 72⟩,
  ⟨473, 328, 6, 8, 88⟩,
  ⟨473, 336, 6, 8, 90⟩,
  ⟨473, 384, 6, 8, 72⟩,
  ⟨473, 385, 4, 10, 86⟩,
  ⟨473, 392, 4, 10, 86⟩,
  ⟨473, 393, 4, 10, 86⟩,
  ⟨473, 400, 6, 10, 88⟩,
  ⟨473, 401, 4, 10, 90⟩,
  ⟨473, 448, 6, 10, 88⟩,
  ⟨473, 456, 4, 10, 90⟩,
  ⟨473, 464, 4, 10, 96⟩]

theorem erdos1011PriceS10A6L7EdgeRange472Keys : erdos1011PriceS10A6L7EdgeRange472Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange472Domain 472 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange472Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange472Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange472 {R J : Nat}
    (hR : 472 ≤ R ∧ R < 474) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange472Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange472Keys erdos1011PriceS10A6L7EdgeRange472Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange472
