import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange791Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange791Table : List Erdos1011PriceWitness := [
  ⟨791, 1, 8, 6, 48⟩,
  ⟨791, 2, 6, 8, 48⟩,
  ⟨791, 4, 8, 6, 46⟩,
  ⟨791, 5, 6, 6, 76⟩,
  ⟨791, 16, 8, 4, 46⟩,
  ⟨791, 17, 6, 6, 74⟩,
  ⟨791, 18, 6, 8, 74⟩,
  ⟨791, 20, 6, 6, 76⟩,
  ⟨791, 21, 6, 8, 90⟩,
  ⟨791, 256, 6, 8, 48⟩,
  ⟨791, 257, 6, 8, 74⟩,
  ⟨791, 258, 6, 8, 74⟩,
  ⟨791, 260, 6, 8, 74⟩,
  ⟨791, 261, 6, 8, 90⟩,
  ⟨791, 272, 6, 8, 74⟩,
  ⟨791, 273, 6, 8, 88⟩,
  ⟨791, 274, 6, 8, 90⟩,
  ⟨791, 276, 6, 8, 90⟩,
  ⟨791, 277, 6, 8, 96⟩,
  ⟨791, 512, 6, 8, 48⟩,
  ⟨791, 513, 6, 8, 74⟩,
  ⟨791, 514, 6, 8, 74⟩,
  ⟨791, 516, 6, 8, 74⟩,
  ⟨791, 517, 6, 8, 90⟩,
  ⟨791, 528, 6, 8, 74⟩,
  ⟨791, 529, 6, 8, 88⟩,
  ⟨791, 530, 6, 8, 90⟩,
  ⟨791, 532, 6, 8, 90⟩,
  ⟨791, 533, 6, 8, 96⟩,
  ⟨791, 768, 6, 8, 74⟩,
  ⟨791, 769, 6, 10, 90⟩,
  ⟨791, 770, 4, 10, 86⟩,
  ⟨791, 772, 6, 10, 90⟩,
  ⟨791, 773, 4, 10, 96⟩,
  ⟨791, 784, 6, 8, 90⟩,
  ⟨791, 785, 6, 10, 94⟩,
  ⟨791, 786, 4, 10, 92⟩,
  ⟨791, 788, 6, 10, 96⟩,
  ⟨791, 789, 6, 10, 92⟩,
  ⟨792, 8, 8, 8, 36⟩,
  ⟨792, 16, 8, 8, 36⟩,
  ⟨792, 256, 8, 8, 36⟩,
  ⟨792, 264, 8, 10, 54⟩,
  ⟨792, 272, 8, 10, 54⟩,
  ⟨792, 512, 8, 8, 36⟩,
  ⟨792, 520, 8, 10, 54⟩,
  ⟨792, 528, 8, 10, 54⟩,
  ⟨792, 768, 8, 10, 54⟩,
  ⟨792, 776, 6, 12, 60⟩,
  ⟨792, 784, 6, 12, 60⟩,
  ⟨793, 1, 8, 6, 40⟩,
  ⟨793, 8, 8, 8, 40⟩,
  ⟨793, 9, 8, 8, 64⟩,
  ⟨793, 16, 8, 8, 40⟩,
  ⟨793, 17, 8, 8, 64⟩,
  ⟨793, 256, 8, 8, 40⟩,
  ⟨793, 257, 8, 8, 66⟩,
  ⟨793, 264, 8, 8, 68⟩,
  ⟨793, 265, 6, 10, 78⟩,
  ⟨793, 272, 8, 8, 68⟩,
  ⟨793, 273, 6, 10, 78⟩,
  ⟨793, 512, 8, 8, 40⟩,
  ⟨793, 513, 8, 8, 66⟩,
  ⟨793, 520, 8, 8, 68⟩,
  ⟨793, 521, 6, 10, 78⟩,
  ⟨793, 528, 8, 8, 68⟩,
  ⟨793, 529, 6, 10, 78⟩,
  ⟨793, 768, 6, 10, 66⟩,
  ⟨793, 769, 6, 10, 76⟩,
  ⟨793, 776, 6, 10, 76⟩,
  ⟨793, 777, 6, 10, 76⟩,
  ⟨793, 784, 6, 10, 76⟩,
  ⟨793, 785, 6, 10, 76⟩]

theorem erdos1011PriceS10A6L7EdgeRange791Keys : erdos1011PriceS10A6L7EdgeRange791Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange791Domain 791 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange791Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange791Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange791 {R J : Nat}
    (hR : 791 ≤ R ∧ R < 794) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange791Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange791Keys erdos1011PriceS10A6L7EdgeRange791Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange791
