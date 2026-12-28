import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range966Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range966Table : List Erdos1011PriceWitness := [
  ⟨966, 2, 6, 4, 42⟩,
  ⟨966, 4, 6, 6, 42⟩,
  ⟨966, 64, 6, 4, 40⟩,
  ⟨966, 66, 6, 6, 66⟩,
  ⟨966, 68, 6, 6, 66⟩,
  ⟨966, 128, 6, 6, 42⟩,
  ⟨966, 130, 6, 6, 68⟩,
  ⟨966, 132, 6, 8, 68⟩,
  ⟨966, 192, 6, 6, 66⟩,
  ⟨966, 194, 6, 8, 82⟩,
  ⟨966, 196, 6, 8, 82⟩,
  ⟨966, 256, 6, 6, 42⟩,
  ⟨966, 258, 6, 6, 68⟩,
  ⟨966, 260, 6, 8, 68⟩,
  ⟨966, 320, 6, 6, 66⟩,
  ⟨966, 322, 6, 8, 82⟩,
  ⟨966, 324, 6, 8, 82⟩,
  ⟨966, 384, 4, 8, 68⟩,
  ⟨966, 386, 4, 8, 80⟩,
  ⟨966, 388, 4, 8, 80⟩,
  ⟨966, 448, 4, 8, 80⟩,
  ⟨966, 450, 4, 8, 88⟩,
  ⟨966, 452, 4, 8, 86⟩,
  ⟨966, 512, 6, 6, 42⟩,
  ⟨966, 514, 6, 6, 68⟩,
  ⟨966, 516, 6, 8, 68⟩,
  ⟨966, 576, 6, 6, 66⟩,
  ⟨966, 578, 6, 8, 82⟩,
  ⟨966, 580, 6, 8, 82⟩,
  ⟨966, 640, 4, 8, 68⟩,
  ⟨966, 642, 4, 8, 80⟩,
  ⟨966, 644, 4, 8, 80⟩,
  ⟨966, 704, 4, 8, 80⟩,
  ⟨966, 706, 4, 8, 88⟩,
  ⟨966, 708, 4, 8, 86⟩,
  ⟨966, 768, 4, 8, 68⟩,
  ⟨966, 770, 4, 8, 80⟩,
  ⟨966, 772, 4, 8, 80⟩,
  ⟨966, 832, 4, 8, 80⟩,
  ⟨966, 834, 4, 8, 88⟩,
  ⟨966, 836, 4, 8, 86⟩,
  ⟨966, 896, 4, 10, 72⟩,
  ⟨966, 898, 3, 10, 75⟩,
  ⟨966, 900, 3, 10, 72⟩,
  ⟨966, 960, 4, 10, 78⟩,
  ⟨966, 962, 2, 10, 74⟩,
  ⟨966, 964, 0, 10, 70⟩]

theorem erdos1011PriceS10A5L7Range966Keys : erdos1011PriceS10A5L7Range966Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range966Domain 966 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range966Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range966Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range966 {R J : Nat}
    (hR : 966 ≤ R ∧ R < 967) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range966Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range966Keys erdos1011PriceS10A5L7Range966Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range966
