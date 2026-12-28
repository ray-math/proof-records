import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range967Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range967Table : List Erdos1011PriceWitness := [
  ⟨967, 1, 4, 4, 38⟩,
  ⟨967, 2, 4, 4, 38⟩,
  ⟨967, 4, 4, 4, 38⟩,
  ⟨967, 5, 4, 6, 60⟩,
  ⟨967, 64, 4, 4, 38⟩,
  ⟨967, 66, 4, 6, 60⟩,
  ⟨967, 68, 4, 4, 60⟩,
  ⟨967, 128, 4, 4, 38⟩,
  ⟨967, 129, 4, 6, 60⟩,
  ⟨967, 130, 4, 6, 60⟩,
  ⟨967, 132, 4, 6, 60⟩,
  ⟨967, 133, 4, 6, 78⟩,
  ⟨967, 192, 4, 6, 60⟩,
  ⟨967, 194, 4, 6, 78⟩,
  ⟨967, 196, 4, 6, 76⟩,
  ⟨967, 256, 4, 4, 38⟩,
  ⟨967, 257, 4, 6, 60⟩,
  ⟨967, 258, 4, 6, 60⟩,
  ⟨967, 260, 4, 6, 60⟩,
  ⟨967, 261, 4, 6, 78⟩,
  ⟨967, 320, 4, 6, 60⟩,
  ⟨967, 322, 4, 6, 78⟩,
  ⟨967, 324, 4, 6, 76⟩,
  ⟨967, 384, 4, 6, 60⟩,
  ⟨967, 385, 4, 8, 78⟩,
  ⟨967, 386, 4, 8, 78⟩,
  ⟨967, 388, 4, 6, 78⟩,
  ⟨967, 389, 3, 8, 90⟩,
  ⟨967, 448, 4, 6, 78⟩,
  ⟨967, 450, 3, 8, 90⟩,
  ⟨967, 452, 4, 8, 88⟩,
  ⟨967, 512, 4, 4, 38⟩,
  ⟨967, 513, 4, 6, 60⟩,
  ⟨967, 514, 4, 6, 60⟩,
  ⟨967, 516, 4, 6, 60⟩,
  ⟨967, 517, 4, 6, 78⟩,
  ⟨967, 576, 4, 6, 60⟩,
  ⟨967, 578, 4, 6, 78⟩,
  ⟨967, 580, 4, 6, 76⟩,
  ⟨967, 640, 4, 6, 60⟩,
  ⟨967, 641, 4, 8, 78⟩,
  ⟨967, 642, 4, 8, 78⟩,
  ⟨967, 644, 4, 6, 78⟩,
  ⟨967, 645, 3, 8, 90⟩,
  ⟨967, 704, 4, 6, 78⟩,
  ⟨967, 706, 3, 8, 90⟩,
  ⟨967, 708, 4, 8, 88⟩,
  ⟨967, 768, 4, 6, 60⟩,
  ⟨967, 769, 4, 8, 78⟩,
  ⟨967, 770, 4, 8, 78⟩,
  ⟨967, 772, 4, 6, 78⟩,
  ⟨967, 773, 3, 8, 90⟩,
  ⟨967, 832, 4, 6, 78⟩,
  ⟨967, 834, 3, 8, 90⟩,
  ⟨967, 836, 4, 8, 88⟩,
  ⟨967, 896, 3, 8, 78⟩,
  ⟨967, 897, 3, 10, 86⟩,
  ⟨967, 898, 3, 10, 86⟩,
  ⟨967, 900, 3, 8, 88⟩,
  ⟨967, 901, 2, 10, 88⟩,
  ⟨967, 960, 3, 8, 88⟩,
  ⟨967, 962, 2, 10, 88⟩,
  ⟨967, 964, 0, 10, 90⟩]

theorem erdos1011PriceS10A5L7Range967Keys : erdos1011PriceS10A5L7Range967Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range967Domain 967 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range967Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range967Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range967 {R J : Nat}
    (hR : 967 ≤ R ∧ R < 968) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range967Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range967Keys erdos1011PriceS10A5L7Range967Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range967
