import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange439Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange439Table : List Erdos1011PriceWitness := [
  ⟨439, 1, 6, 4, 48⟩,
  ⟨439, 2, 6, 6, 48⟩,
  ⟨439, 4, 6, 4, 48⟩,
  ⟨439, 5, 6, 6, 78⟩,
  ⟨439, 16, 6, 4, 48⟩,
  ⟨439, 17, 6, 6, 78⟩,
  ⟨439, 18, 6, 6, 80⟩,
  ⟨439, 20, 6, 6, 80⟩,
  ⟨439, 21, 6, 6, 100⟩,
  ⟨439, 32, 6, 4, 48⟩,
  ⟨439, 33, 6, 6, 80⟩,
  ⟨439, 34, 6, 6, 80⟩,
  ⟨439, 36, 6, 6, 78⟩,
  ⟨439, 37, 6, 6, 100⟩,
  ⟨439, 128, 6, 6, 48⟩,
  ⟨439, 129, 6, 6, 80⟩,
  ⟨439, 130, 4, 8, 76⟩,
  ⟨439, 132, 6, 6, 80⟩,
  ⟨439, 133, 4, 8, 98⟩,
  ⟨439, 144, 6, 6, 80⟩,
  ⟨439, 145, 4, 8, 98⟩,
  ⟨439, 146, 4, 8, 92⟩,
  ⟨439, 148, 4, 8, 100⟩,
  ⟨439, 149, 4, 8, 108⟩,
  ⟨439, 160, 6, 6, 80⟩,
  ⟨439, 161, 4, 8, 100⟩,
  ⟨439, 162, 4, 8, 92⟩,
  ⟨439, 164, 4, 8, 98⟩,
  ⟨439, 165, 4, 8, 108⟩,
  ⟨439, 256, 6, 6, 48⟩,
  ⟨439, 257, 6, 6, 80⟩,
  ⟨439, 258, 4, 8, 76⟩,
  ⟨439, 260, 6, 6, 80⟩,
  ⟨439, 261, 4, 8, 98⟩,
  ⟨439, 272, 6, 6, 80⟩,
  ⟨439, 273, 4, 8, 98⟩,
  ⟨439, 274, 4, 8, 92⟩,
  ⟨439, 276, 4, 8, 100⟩,
  ⟨439, 277, 4, 8, 108⟩,
  ⟨439, 288, 6, 6, 80⟩,
  ⟨439, 289, 4, 8, 100⟩,
  ⟨439, 290, 4, 8, 92⟩,
  ⟨439, 292, 4, 8, 98⟩,
  ⟨439, 293, 4, 8, 108⟩,
  ⟨439, 384, 4, 8, 76⟩,
  ⟨439, 385, 4, 8, 92⟩,
  ⟨439, 386, 4, 10, 88⟩,
  ⟨439, 388, 4, 8, 92⟩,
  ⟨439, 389, 4, 8, 102⟩,
  ⟨439, 400, 4, 8, 92⟩,
  ⟨439, 401, 4, 8, 102⟩,
  ⟨439, 402, 3, 10, 97⟩,
  ⟨439, 404, 4, 10, 104⟩,
  ⟨439, 405, 4, 10, 106⟩,
  ⟨439, 416, 4, 8, 92⟩,
  ⟨439, 417, 4, 10, 104⟩,
  ⟨439, 418, 3, 10, 97⟩,
  ⟨439, 420, 4, 8, 102⟩,
  ⟨439, 421, 4, 10, 106⟩,
  ⟨440, 8, 8, 6, 40⟩,
  ⟨440, 16, 8, 8, 40⟩,
  ⟨440, 32, 8, 6, 40⟩,
  ⟨440, 40, 8, 8, 64⟩,
  ⟨440, 128, 8, 8, 40⟩,
  ⟨440, 136, 8, 8, 66⟩,
  ⟨440, 144, 6, 10, 66⟩,
  ⟨440, 160, 8, 8, 66⟩,
  ⟨440, 168, 6, 10, 78⟩,
  ⟨440, 256, 8, 8, 40⟩,
  ⟨440, 264, 8, 8, 66⟩,
  ⟨440, 272, 6, 10, 66⟩,
  ⟨440, 288, 8, 8, 66⟩,
  ⟨440, 296, 6, 10, 78⟩,
  ⟨440, 384, 6, 10, 66⟩,
  ⟨440, 392, 6, 10, 76⟩,
  ⟨440, 400, 6, 10, 76⟩,
  ⟨440, 416, 6, 10, 76⟩,
  ⟨440, 424, 6, 10, 78⟩]

theorem erdos1011PriceS10A6L7EdgeRange439Keys : erdos1011PriceS10A6L7EdgeRange439Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange439Domain 439 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange439Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange439Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange439 {R J : Nat}
    (hR : 439 ≤ R ∧ R < 441) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange439Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange439Keys erdos1011PriceS10A6L7EdgeRange439Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange439
