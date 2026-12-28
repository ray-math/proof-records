import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range439Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range439Table : List Erdos1011PriceWitness := [
  ⟨439, 1, 6, 6, 52⟩,
  ⟨439, 2, 6, 6, 52⟩,
  ⟨439, 4, 6, 4, 52⟩,
  ⟨439, 5, 6, 6, 84⟩,
  ⟨439, 16, 6, 4, 52⟩,
  ⟨439, 18, 6, 6, 84⟩,
  ⟨439, 20, 6, 6, 84⟩,
  ⟨439, 32, 6, 6, 52⟩,
  ⟨439, 33, 6, 8, 82⟩,
  ⟨439, 34, 6, 8, 82⟩,
  ⟨439, 36, 6, 6, 84⟩,
  ⟨439, 37, 6, 8, 102⟩,
  ⟨439, 48, 6, 6, 84⟩,
  ⟨439, 50, 6, 8, 102⟩,
  ⟨439, 52, 6, 8, 104⟩,
  ⟨439, 128, 6, 6, 52⟩,
  ⟨439, 129, 6, 8, 82⟩,
  ⟨439, 130, 6, 8, 82⟩,
  ⟨439, 132, 6, 6, 84⟩,
  ⟨439, 133, 6, 8, 102⟩,
  ⟨439, 144, 6, 6, 84⟩,
  ⟨439, 146, 6, 8, 102⟩,
  ⟨439, 148, 6, 8, 104⟩,
  ⟨439, 160, 6, 8, 82⟩,
  ⟨439, 161, 4, 8, 96⟩,
  ⟨439, 162, 4, 8, 96⟩,
  ⟨439, 164, 6, 8, 102⟩,
  ⟨439, 165, 4, 8, 102⟩,
  ⟨439, 176, 6, 8, 102⟩,
  ⟨439, 178, 4, 8, 102⟩,
  ⟨439, 180, 4, 8, 110⟩,
  ⟨439, 256, 6, 6, 52⟩,
  ⟨439, 257, 6, 8, 82⟩,
  ⟨439, 258, 6, 8, 82⟩,
  ⟨439, 260, 6, 6, 84⟩,
  ⟨439, 261, 6, 8, 102⟩,
  ⟨439, 272, 6, 6, 84⟩,
  ⟨439, 274, 6, 8, 102⟩,
  ⟨439, 276, 6, 8, 104⟩,
  ⟨439, 288, 6, 8, 82⟩,
  ⟨439, 289, 4, 8, 96⟩,
  ⟨439, 290, 4, 8, 96⟩,
  ⟨439, 292, 6, 8, 102⟩,
  ⟨439, 293, 4, 8, 102⟩,
  ⟨439, 304, 6, 8, 102⟩,
  ⟨439, 306, 4, 8, 102⟩,
  ⟨439, 308, 4, 8, 110⟩,
  ⟨439, 384, 6, 8, 82⟩,
  ⟨439, 385, 4, 8, 96⟩,
  ⟨439, 386, 4, 8, 96⟩,
  ⟨439, 388, 6, 8, 102⟩,
  ⟨439, 389, 4, 8, 102⟩,
  ⟨439, 400, 6, 8, 102⟩,
  ⟨439, 402, 4, 8, 102⟩,
  ⟨439, 404, 4, 8, 110⟩,
  ⟨439, 416, 4, 8, 96⟩,
  ⟨439, 417, 4, 8, 94⟩,
  ⟨439, 418, 4, 8, 94⟩,
  ⟨439, 420, 4, 8, 102⟩,
  ⟨439, 432, 4, 8, 102⟩]

theorem erdos1011PriceS10A4L5Range439Keys : erdos1011PriceS10A4L5Range439Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range439Domain 439 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range439Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range439Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range439 {R J : Nat}
    (hR : 439 ≤ R ∧ R < 440) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range439Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range439Keys erdos1011PriceS10A4L5Range439Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range439
