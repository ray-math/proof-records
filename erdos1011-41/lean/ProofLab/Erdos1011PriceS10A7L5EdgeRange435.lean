import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange435Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange435Table : List Erdos1011PriceWitness := [
  ⟨435, 1, 8, 8, 48⟩,
  ⟨435, 2, 8, 6, 48⟩,
  ⟨435, 16, 8, 6, 48⟩,
  ⟨435, 18, 6, 8, 80⟩,
  ⟨435, 32, 8, 8, 48⟩,
  ⟨435, 33, 6, 8, 80⟩,
  ⟨435, 34, 6, 8, 80⟩,
  ⟨435, 48, 6, 8, 80⟩,
  ⟨435, 50, 6, 8, 96⟩,
  ⟨435, 128, 8, 8, 48⟩,
  ⟨435, 129, 6, 8, 80⟩,
  ⟨435, 130, 6, 8, 80⟩,
  ⟨435, 144, 6, 8, 80⟩,
  ⟨435, 146, 6, 8, 96⟩,
  ⟨435, 160, 6, 8, 80⟩,
  ⟨435, 161, 6, 10, 96⟩,
  ⟨435, 162, 6, 10, 96⟩,
  ⟨435, 176, 6, 10, 96⟩,
  ⟨435, 178, 6, 10, 102⟩,
  ⟨435, 256, 8, 8, 48⟩,
  ⟨435, 257, 6, 8, 80⟩,
  ⟨435, 258, 6, 8, 80⟩,
  ⟨435, 272, 6, 8, 80⟩,
  ⟨435, 274, 6, 8, 96⟩,
  ⟨435, 288, 6, 8, 80⟩,
  ⟨435, 289, 6, 10, 96⟩,
  ⟨435, 290, 6, 10, 96⟩,
  ⟨435, 304, 6, 10, 96⟩,
  ⟨435, 306, 6, 10, 102⟩,
  ⟨435, 384, 6, 8, 80⟩,
  ⟨435, 385, 6, 10, 96⟩,
  ⟨435, 386, 6, 10, 96⟩,
  ⟨435, 400, 6, 10, 96⟩,
  ⟨435, 402, 6, 10, 102⟩,
  ⟨435, 416, 6, 10, 96⟩,
  ⟨435, 417, 4, 12, 104⟩,
  ⟨435, 418, 6, 12, 104⟩,
  ⟨435, 432, 6, 12, 104⟩,
  ⟨435, 434, 6, 12, 100⟩,
  ⟨436, 4, 10, 6, 48⟩,
  ⟨436, 16, 10, 6, 48⟩,
  ⟨436, 20, 8, 8, 76⟩,
  ⟨436, 32, 8, 10, 50⟩,
  ⟨436, 36, 8, 10, 76⟩,
  ⟨436, 48, 8, 10, 76⟩,
  ⟨436, 52, 8, 10, 86⟩,
  ⟨436, 128, 8, 10, 50⟩,
  ⟨436, 132, 8, 10, 76⟩,
  ⟨436, 144, 8, 10, 76⟩,
  ⟨436, 148, 8, 10, 86⟩,
  ⟨436, 160, 8, 10, 76⟩,
  ⟨436, 164, 8, 10, 88⟩,
  ⟨436, 176, 8, 10, 88⟩,
  ⟨436, 180, 8, 12, 84⟩,
  ⟨436, 256, 8, 10, 50⟩,
  ⟨436, 260, 8, 10, 76⟩,
  ⟨436, 272, 8, 10, 76⟩,
  ⟨436, 276, 8, 10, 86⟩,
  ⟨436, 288, 8, 10, 76⟩,
  ⟨436, 292, 8, 10, 88⟩,
  ⟨436, 304, 8, 10, 88⟩,
  ⟨436, 308, 8, 12, 84⟩,
  ⟨436, 384, 8, 10, 76⟩,
  ⟨436, 388, 8, 10, 88⟩,
  ⟨436, 400, 8, 10, 88⟩,
  ⟨436, 404, 8, 12, 84⟩,
  ⟨436, 416, 6, 12, 80⟩,
  ⟨436, 420, 4, 12, 80⟩,
  ⟨436, 432, 4, 12, 80⟩,
  ⟨436, 436, 0, 12, 70⟩]

theorem erdos1011PriceS10A7L5EdgeRange435Keys : erdos1011PriceS10A7L5EdgeRange435Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange435Domain 435 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange435Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange435Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange435 {R J : Nat}
    (hR : 435 ≤ R ∧ R < 437) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange435Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange435Keys erdos1011PriceS10A7L5EdgeRange435Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange435
