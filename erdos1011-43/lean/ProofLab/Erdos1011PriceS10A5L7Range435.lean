import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range435Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range435Table : List Erdos1011PriceWitness := [
  ⟨435, 1, 8, 6, 46⟩,
  ⟨435, 2, 6, 6, 48⟩,
  ⟨435, 16, 6, 6, 48⟩,
  ⟨435, 17, 6, 6, 74⟩,
  ⟨435, 18, 6, 8, 72⟩,
  ⟨435, 32, 8, 6, 46⟩,
  ⟨435, 33, 6, 6, 76⟩,
  ⟨435, 34, 6, 6, 74⟩,
  ⟨435, 128, 6, 8, 46⟩,
  ⟨435, 129, 6, 8, 72⟩,
  ⟨435, 130, 6, 8, 72⟩,
  ⟨435, 144, 6, 8, 72⟩,
  ⟨435, 145, 6, 8, 88⟩,
  ⟨435, 146, 6, 8, 88⟩,
  ⟨435, 160, 6, 8, 72⟩,
  ⟨435, 161, 6, 8, 90⟩,
  ⟨435, 162, 6, 8, 88⟩,
  ⟨435, 256, 6, 8, 46⟩,
  ⟨435, 257, 6, 8, 72⟩,
  ⟨435, 258, 6, 8, 72⟩,
  ⟨435, 272, 6, 8, 72⟩,
  ⟨435, 273, 6, 8, 88⟩,
  ⟨435, 274, 6, 8, 88⟩,
  ⟨435, 288, 6, 8, 72⟩,
  ⟨435, 289, 6, 8, 90⟩,
  ⟨435, 290, 6, 8, 88⟩,
  ⟨435, 384, 6, 8, 72⟩,
  ⟨435, 385, 6, 10, 88⟩,
  ⟨435, 386, 4, 10, 84⟩,
  ⟨435, 400, 4, 10, 84⟩,
  ⟨435, 401, 4, 10, 86⟩,
  ⟨435, 402, 4, 10, 80⟩,
  ⟨435, 416, 6, 10, 88⟩,
  ⟨435, 417, 4, 10, 92⟩,
  ⟨435, 418, 4, 10, 86⟩,
  ⟨436, 4, 8, 6, 42⟩,
  ⟨436, 16, 8, 6, 44⟩,
  ⟨436, 20, 8, 8, 68⟩,
  ⟨436, 32, 8, 8, 44⟩,
  ⟨436, 36, 8, 8, 68⟩,
  ⟨436, 128, 8, 8, 44⟩,
  ⟨436, 132, 8, 8, 68⟩,
  ⟨436, 144, 8, 8, 70⟩,
  ⟨436, 148, 8, 10, 80⟩,
  ⟨436, 160, 8, 10, 70⟩,
  ⟨436, 164, 8, 10, 80⟩,
  ⟨436, 256, 8, 8, 44⟩,
  ⟨436, 260, 8, 8, 68⟩,
  ⟨436, 272, 8, 8, 70⟩,
  ⟨436, 276, 8, 10, 80⟩,
  ⟨436, 288, 8, 10, 70⟩,
  ⟨436, 292, 8, 10, 80⟩,
  ⟨436, 384, 6, 10, 62⟩,
  ⟨436, 388, 6, 10, 72⟩,
  ⟨436, 400, 6, 10, 70⟩,
  ⟨436, 404, 6, 10, 68⟩,
  ⟨436, 416, 6, 10, 68⟩,
  ⟨436, 420, 6, 10, 66⟩]

theorem erdos1011PriceS10A5L7Range435Keys : erdos1011PriceS10A5L7Range435Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range435Domain 435 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range435Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range435Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range435 {R J : Nat}
    (hR : 435 ≤ R ∧ R < 437) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range435Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range435Keys erdos1011PriceS10A5L7Range435Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range435
