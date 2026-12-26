import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange438Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange438Table : List Erdos1011PriceWitness := [
  ⟨438, 2, 6, 6, 48⟩,
  ⟨438, 4, 8, 6, 46⟩,
  ⟨438, 16, 8, 6, 46⟩,
  ⟨438, 18, 6, 6, 74⟩,
  ⟨438, 20, 6, 6, 76⟩,
  ⟨438, 32, 6, 6, 48⟩,
  ⟨438, 34, 6, 8, 72⟩,
  ⟨438, 36, 6, 6, 74⟩,
  ⟨438, 128, 6, 8, 46⟩,
  ⟨438, 130, 6, 8, 72⟩,
  ⟨438, 132, 6, 8, 72⟩,
  ⟨438, 144, 6, 8, 72⟩,
  ⟨438, 146, 6, 8, 88⟩,
  ⟨438, 148, 6, 8, 90⟩,
  ⟨438, 160, 6, 8, 72⟩,
  ⟨438, 162, 6, 8, 88⟩,
  ⟨438, 164, 6, 8, 88⟩,
  ⟨438, 256, 6, 8, 46⟩,
  ⟨438, 258, 6, 8, 72⟩,
  ⟨438, 260, 6, 8, 72⟩,
  ⟨438, 272, 6, 8, 72⟩,
  ⟨438, 274, 6, 8, 88⟩,
  ⟨438, 276, 6, 8, 90⟩,
  ⟨438, 288, 6, 8, 72⟩,
  ⟨438, 290, 6, 8, 88⟩,
  ⟨438, 292, 6, 8, 88⟩,
  ⟨438, 384, 6, 8, 72⟩,
  ⟨438, 386, 4, 10, 86⟩,
  ⟨438, 388, 6, 10, 88⟩,
  ⟨438, 400, 6, 10, 88⟩,
  ⟨438, 402, 4, 10, 90⟩,
  ⟨438, 404, 4, 10, 96⟩,
  ⟨438, 416, 4, 10, 86⟩,
  ⟨438, 418, 4, 10, 86⟩,
  ⟨438, 420, 4, 10, 90⟩]

theorem erdos1011PriceS10A6L7EdgeRange438Keys : erdos1011PriceS10A6L7EdgeRange438Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange438Domain 438 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange438Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange438Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange438 {R J : Nat}
    (hR : 438 ≤ R ∧ R < 439) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange438Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange438Keys erdos1011PriceS10A6L7EdgeRange438Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange438
