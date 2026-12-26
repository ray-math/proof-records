import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range596Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range596Table : List Erdos1011PriceWitness := [
  ⟨596, 4, 10, 8, 40⟩,
  ⟨596, 16, 10, 8, 38⟩,
  ⟨596, 20, 10, 8, 60⟩,
  ⟨596, 64, 10, 8, 40⟩,
  ⟨596, 68, 10, 8, 60⟩,
  ⟨596, 80, 10, 8, 60⟩,
  ⟨596, 84, 10, 10, 60⟩,
  ⟨596, 512, 8, 10, 38⟩,
  ⟨596, 516, 8, 10, 54⟩,
  ⟨596, 528, 8, 10, 56⟩,
  ⟨596, 532, 8, 10, 56⟩,
  ⟨596, 576, 8, 10, 54⟩,
  ⟨596, 580, 6, 10, 52⟩,
  ⟨596, 592, 8, 10, 56⟩,
  ⟨596, 596, 0, 10, 40⟩,
  ⟨597, 1, 10, 8, 50⟩,
  ⟨597, 4, 10, 6, 48⟩,
  ⟨597, 5, 8, 8, 80⟩,
  ⟨597, 16, 10, 6, 48⟩,
  ⟨597, 17, 8, 8, 78⟩,
  ⟨597, 20, 10, 8, 76⟩,
  ⟨597, 21, 8, 8, 90⟩,
  ⟨597, 64, 10, 8, 50⟩,
  ⟨597, 68, 8, 8, 78⟩,
  ⟨597, 80, 8, 8, 80⟩,
  ⟨597, 84, 8, 8, 90⟩,
  ⟨597, 512, 8, 10, 46⟩,
  ⟨597, 513, 8, 10, 70⟩,
  ⟨597, 516, 8, 10, 72⟩,
  ⟨597, 517, 6, 10, 80⟩,
  ⟨597, 528, 8, 10, 72⟩,
  ⟨597, 529, 6, 10, 80⟩,
  ⟨597, 532, 8, 10, 82⟩,
  ⟨597, 533, 8, 10, 74⟩,
  ⟨597, 576, 8, 10, 70⟩,
  ⟨597, 580, 6, 10, 80⟩,
  ⟨597, 592, 6, 10, 80⟩,
  ⟨597, 596, 8, 10, 74⟩,
  ⟨598, 2, 10, 8, 50⟩,
  ⟨598, 4, 10, 8, 50⟩,
  ⟨598, 16, 10, 6, 48⟩,
  ⟨598, 18, 8, 8, 78⟩,
  ⟨598, 20, 8, 8, 80⟩,
  ⟨598, 64, 10, 6, 48⟩,
  ⟨598, 66, 8, 8, 80⟩,
  ⟨598, 68, 8, 8, 78⟩,
  ⟨598, 80, 10, 8, 76⟩,
  ⟨598, 82, 8, 8, 90⟩,
  ⟨598, 84, 8, 8, 90⟩,
  ⟨598, 512, 8, 10, 46⟩,
  ⟨598, 514, 8, 10, 70⟩,
  ⟨598, 516, 8, 10, 70⟩,
  ⟨598, 528, 8, 10, 72⟩,
  ⟨598, 530, 6, 10, 80⟩,
  ⟨598, 532, 6, 10, 80⟩,
  ⟨598, 576, 8, 10, 72⟩,
  ⟨598, 578, 6, 10, 80⟩,
  ⟨598, 580, 6, 10, 80⟩,
  ⟨598, 592, 8, 10, 82⟩,
  ⟨598, 594, 8, 10, 74⟩,
  ⟨598, 596, 8, 10, 74⟩]

theorem erdos1011PriceS10A5L7Range596Keys : erdos1011PriceS10A5L7Range596Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range596Domain 596 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range596Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range596Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range596 {R J : Nat}
    (hR : 596 ≤ R ∧ R < 599) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range596Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range596Keys erdos1011PriceS10A5L7Range596Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range596
