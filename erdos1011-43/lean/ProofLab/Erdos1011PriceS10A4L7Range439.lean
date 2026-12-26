import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range439Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range439Table : List Erdos1011PriceWitness := [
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
  ⟨439, 130, 4, 8, 74⟩,
  ⟨439, 132, 6, 6, 80⟩,
  ⟨439, 133, 4, 8, 96⟩,
  ⟨439, 144, 6, 6, 80⟩,
  ⟨439, 145, 4, 8, 96⟩,
  ⟨439, 146, 4, 8, 88⟩,
  ⟨439, 148, 4, 8, 96⟩,
  ⟨439, 149, 4, 8, 102⟩,
  ⟨439, 160, 6, 6, 80⟩,
  ⟨439, 161, 4, 8, 96⟩,
  ⟨439, 162, 4, 8, 88⟩,
  ⟨439, 164, 4, 8, 96⟩,
  ⟨439, 165, 4, 8, 102⟩,
  ⟨439, 256, 6, 6, 48⟩,
  ⟨439, 257, 6, 6, 80⟩,
  ⟨439, 258, 4, 8, 74⟩,
  ⟨439, 260, 6, 6, 80⟩,
  ⟨439, 261, 4, 8, 96⟩,
  ⟨439, 272, 6, 6, 80⟩,
  ⟨439, 273, 4, 8, 96⟩,
  ⟨439, 274, 4, 8, 88⟩,
  ⟨439, 276, 4, 8, 96⟩,
  ⟨439, 277, 4, 8, 102⟩,
  ⟨439, 288, 6, 6, 80⟩,
  ⟨439, 289, 4, 8, 96⟩,
  ⟨439, 290, 4, 8, 88⟩,
  ⟨439, 292, 4, 8, 96⟩,
  ⟨439, 293, 4, 8, 102⟩,
  ⟨439, 384, 4, 8, 74⟩,
  ⟨439, 385, 4, 8, 88⟩,
  ⟨439, 386, 4, 8, 80⟩,
  ⟨439, 388, 4, 8, 88⟩,
  ⟨439, 389, 4, 8, 94⟩,
  ⟨439, 400, 4, 8, 88⟩,
  ⟨439, 401, 4, 8, 94⟩,
  ⟨439, 402, 3, 8, 85⟩,
  ⟨439, 404, 4, 8, 94⟩,
  ⟨439, 416, 4, 8, 88⟩,
  ⟨439, 417, 4, 8, 94⟩,
  ⟨439, 418, 3, 8, 85⟩,
  ⟨439, 420, 4, 8, 94⟩,
  ⟨440, 8, 8, 6, 40⟩,
  ⟨440, 16, 8, 8, 40⟩,
  ⟨440, 32, 8, 6, 40⟩,
  ⟨440, 40, 8, 8, 64⟩,
  ⟨440, 128, 8, 8, 40⟩,
  ⟨440, 136, 8, 8, 64⟩,
  ⟨440, 144, 6, 8, 62⟩,
  ⟨440, 160, 8, 8, 64⟩,
  ⟨440, 168, 6, 8, 72⟩,
  ⟨440, 256, 8, 8, 40⟩,
  ⟨440, 264, 8, 8, 64⟩,
  ⟨440, 272, 6, 8, 62⟩,
  ⟨440, 288, 8, 8, 64⟩,
  ⟨440, 296, 6, 8, 72⟩,
  ⟨440, 384, 6, 8, 62⟩,
  ⟨440, 392, 6, 8, 68⟩,
  ⟨440, 400, 6, 8, 64⟩,
  ⟨440, 416, 6, 8, 68⟩,
  ⟨440, 424, 6, 8, 62⟩]

theorem erdos1011PriceS10A4L7Range439Keys : erdos1011PriceS10A4L7Range439Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range439Domain 439 2 := by decide +kernel

theorem erdos1011PriceS10A4L7Range439Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range439Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range439 {R J : Nat}
    (hR : 439 ≤ R ∧ R < 441) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range439Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range439Keys erdos1011PriceS10A4L7Range439Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range439
