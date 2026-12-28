import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange661Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange661Table : List Erdos1011PriceWitness := [
  ⟨661, 1, 8, 6, 48⟩,
  ⟨661, 4, 8, 6, 46⟩,
  ⟨661, 5, 8, 6, 72⟩,
  ⟨661, 16, 8, 6, 48⟩,
  ⟨661, 17, 8, 6, 72⟩,
  ⟨661, 20, 8, 6, 72⟩,
  ⟨661, 21, 8, 8, 80⟩,
  ⟨661, 128, 8, 10, 46⟩,
  ⟨661, 129, 8, 10, 72⟩,
  ⟨661, 132, 8, 8, 72⟩,
  ⟨661, 133, 8, 10, 82⟩,
  ⟨661, 144, 8, 10, 72⟩,
  ⟨661, 145, 8, 10, 82⟩,
  ⟨661, 148, 8, 10, 82⟩,
  ⟨661, 149, 8, 10, 76⟩,
  ⟨661, 512, 8, 10, 46⟩,
  ⟨661, 513, 8, 10, 72⟩,
  ⟨661, 516, 8, 8, 72⟩,
  ⟨661, 517, 8, 10, 82⟩,
  ⟨661, 528, 8, 10, 72⟩,
  ⟨661, 529, 8, 10, 82⟩,
  ⟨661, 532, 8, 10, 82⟩,
  ⟨661, 533, 8, 10, 76⟩,
  ⟨661, 640, 6, 10, 64⟩,
  ⟨661, 641, 4, 10, 74⟩,
  ⟨661, 644, 6, 10, 74⟩,
  ⟨661, 645, 4, 10, 74⟩,
  ⟨661, 656, 4, 10, 74⟩,
  ⟨661, 657, 4, 10, 68⟩,
  ⟨661, 660, 4, 10, 74⟩,
  ⟨661, 661, 0, 12, 60⟩,
  ⟨662, 2, 8, 8, 44⟩,
  ⟨662, 4, 8, 6, 44⟩,
  ⟨662, 16, 8, 6, 42⟩,
  ⟨662, 18, 8, 8, 68⟩,
  ⟨662, 20, 8, 8, 68⟩,
  ⟨662, 128, 8, 8, 44⟩,
  ⟨662, 130, 8, 10, 70⟩,
  ⟨662, 132, 8, 8, 70⟩,
  ⟨662, 144, 8, 8, 68⟩,
  ⟨662, 146, 8, 10, 80⟩,
  ⟨662, 148, 8, 10, 80⟩,
  ⟨662, 512, 8, 8, 44⟩,
  ⟨662, 514, 8, 10, 70⟩,
  ⟨662, 516, 8, 8, 70⟩,
  ⟨662, 528, 8, 8, 68⟩,
  ⟨662, 530, 8, 10, 80⟩,
  ⟨662, 532, 8, 10, 80⟩,
  ⟨662, 640, 6, 10, 64⟩,
  ⟨662, 642, 6, 10, 74⟩,
  ⟨662, 644, 6, 10, 74⟩,
  ⟨662, 656, 6, 10, 74⟩,
  ⟨662, 658, 6, 10, 74⟩,
  ⟨662, 660, 6, 10, 76⟩]

theorem erdos1011PriceS10A6L7EdgeRange661Keys : erdos1011PriceS10A6L7EdgeRange661Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange661Domain 661 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange661Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange661Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange661 {R J : Nat}
    (hR : 661 ≤ R ∧ R < 663) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange661Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange661Keys erdos1011PriceS10A6L7EdgeRange661Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange661
