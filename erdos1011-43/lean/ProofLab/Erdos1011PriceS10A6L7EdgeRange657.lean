import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange657Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange657Table : List Erdos1011PriceWitness := [
  ⟨657, 1, 10, 8, 38⟩,
  ⟨657, 16, 10, 8, 38⟩,
  ⟨657, 17, 8, 8, 56⟩,
  ⟨657, 128, 8, 10, 38⟩,
  ⟨657, 129, 8, 10, 56⟩,
  ⟨657, 144, 8, 10, 56⟩,
  ⟨657, 145, 8, 10, 58⟩,
  ⟨657, 512, 8, 10, 38⟩,
  ⟨657, 513, 8, 10, 56⟩,
  ⟨657, 528, 8, 10, 56⟩,
  ⟨657, 529, 8, 10, 58⟩,
  ⟨657, 640, 6, 10, 56⟩,
  ⟨657, 641, 6, 12, 58⟩,
  ⟨657, 656, 6, 12, 58⟩,
  ⟨657, 657, 0, 12, 48⟩,
  ⟨658, 2, 10, 8, 38⟩,
  ⟨658, 16, 10, 8, 38⟩,
  ⟨658, 18, 8, 8, 56⟩,
  ⟨658, 128, 8, 10, 38⟩,
  ⟨658, 130, 8, 10, 56⟩,
  ⟨658, 144, 8, 10, 56⟩,
  ⟨658, 146, 8, 10, 58⟩,
  ⟨658, 512, 8, 10, 38⟩,
  ⟨658, 514, 8, 10, 56⟩,
  ⟨658, 528, 8, 10, 56⟩,
  ⟨658, 530, 8, 10, 58⟩,
  ⟨658, 640, 6, 10, 56⟩,
  ⟨658, 642, 6, 12, 58⟩,
  ⟨658, 656, 6, 12, 58⟩,
  ⟨658, 658, 0, 12, 48⟩,
  ⟨659, 1, 8, 8, 40⟩,
  ⟨659, 2, 8, 8, 40⟩,
  ⟨659, 16, 8, 6, 40⟩,
  ⟨659, 17, 8, 8, 64⟩,
  ⟨659, 18, 8, 8, 64⟩,
  ⟨659, 128, 8, 8, 40⟩,
  ⟨659, 129, 8, 8, 68⟩,
  ⟨659, 130, 8, 8, 68⟩,
  ⟨659, 144, 8, 8, 66⟩,
  ⟨659, 145, 6, 10, 78⟩,
  ⟨659, 146, 6, 10, 78⟩,
  ⟨659, 512, 8, 8, 40⟩,
  ⟨659, 513, 8, 8, 68⟩,
  ⟨659, 514, 8, 8, 68⟩,
  ⟨659, 528, 8, 8, 66⟩,
  ⟨659, 529, 6, 10, 78⟩,
  ⟨659, 530, 6, 10, 78⟩,
  ⟨659, 640, 6, 10, 66⟩,
  ⟨659, 641, 6, 10, 76⟩,
  ⟨659, 642, 6, 10, 76⟩,
  ⟨659, 656, 6, 10, 76⟩,
  ⟨659, 657, 6, 10, 76⟩,
  ⟨659, 658, 6, 10, 76⟩,
  ⟨660, 4, 10, 6, 38⟩,
  ⟨660, 16, 10, 6, 38⟩,
  ⟨660, 20, 10, 8, 56⟩,
  ⟨660, 128, 8, 10, 40⟩,
  ⟨660, 132, 8, 10, 58⟩,
  ⟨660, 144, 8, 10, 58⟩,
  ⟨660, 148, 8, 10, 60⟩,
  ⟨660, 512, 8, 10, 40⟩,
  ⟨660, 516, 8, 10, 58⟩,
  ⟨660, 528, 8, 10, 58⟩,
  ⟨660, 532, 8, 10, 60⟩,
  ⟨660, 640, 6, 12, 52⟩,
  ⟨660, 644, 6, 12, 56⟩,
  ⟨660, 656, 6, 12, 56⟩,
  ⟨660, 660, 0, 12, 48⟩]

theorem erdos1011PriceS10A6L7EdgeRange657Keys : erdos1011PriceS10A6L7EdgeRange657Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange657Domain 657 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange657Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange657Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange657 {R J : Nat}
    (hR : 657 ≤ R ∧ R < 661) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange657Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange657Keys erdos1011PriceS10A6L7EdgeRange657Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange657
