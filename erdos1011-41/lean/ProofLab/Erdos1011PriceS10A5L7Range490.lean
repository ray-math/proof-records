import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range490Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range490Table : List Erdos1011PriceWitness := [
  ⟨490, 2, 8, 4, 50⟩,
  ⟨490, 8, 8, 4, 50⟩,
  ⟨490, 10, 8, 6, 80⟩,
  ⟨490, 32, 8, 6, 52⟩,
  ⟨490, 34, 8, 6, 82⟩,
  ⟨490, 40, 8, 6, 84⟩,
  ⟨490, 42, 8, 6, 100⟩,
  ⟨490, 64, 8, 6, 52⟩,
  ⟨490, 66, 8, 6, 84⟩,
  ⟨490, 72, 8, 6, 82⟩,
  ⟨490, 74, 8, 6, 100⟩,
  ⟨490, 128, 8, 8, 52⟩,
  ⟨490, 130, 6, 8, 82⟩,
  ⟨490, 136, 6, 8, 82⟩,
  ⟨490, 138, 6, 8, 96⟩,
  ⟨490, 160, 6, 8, 82⟩,
  ⟨490, 162, 6, 8, 96⟩,
  ⟨490, 168, 6, 8, 98⟩,
  ⟨490, 170, 6, 8, 102⟩,
  ⟨490, 192, 6, 8, 82⟩,
  ⟨490, 194, 6, 8, 98⟩,
  ⟨490, 200, 6, 8, 96⟩,
  ⟨490, 202, 6, 8, 102⟩,
  ⟨490, 256, 8, 8, 52⟩,
  ⟨490, 258, 6, 8, 82⟩,
  ⟨490, 264, 6, 8, 82⟩,
  ⟨490, 266, 6, 8, 96⟩,
  ⟨490, 288, 6, 8, 82⟩,
  ⟨490, 290, 6, 8, 96⟩,
  ⟨490, 296, 6, 8, 98⟩,
  ⟨490, 298, 6, 8, 102⟩,
  ⟨490, 320, 6, 8, 82⟩,
  ⟨490, 322, 6, 8, 98⟩,
  ⟨490, 328, 6, 8, 96⟩,
  ⟨490, 330, 6, 8, 102⟩,
  ⟨490, 384, 6, 10, 72⟩,
  ⟨490, 386, 4, 10, 88⟩,
  ⟨490, 392, 4, 10, 88⟩,
  ⟨490, 394, 4, 10, 92⟩,
  ⟨490, 416, 4, 10, 80⟩,
  ⟨490, 418, 4, 10, 84⟩,
  ⟨490, 424, 4, 10, 84⟩,
  ⟨490, 426, 4, 10, 80⟩,
  ⟨490, 448, 4, 10, 80⟩,
  ⟨490, 450, 4, 10, 84⟩,
  ⟨490, 456, 4, 10, 84⟩,
  ⟨490, 458, 4, 10, 80⟩]

theorem erdos1011PriceS10A5L7Range490Keys : erdos1011PriceS10A5L7Range490Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range490Domain 490 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range490Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range490Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range490 {R J : Nat}
    (hR : 490 ≤ R ∧ R < 491) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range490Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range490Keys erdos1011PriceS10A5L7Range490Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range490
