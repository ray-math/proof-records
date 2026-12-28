import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange689Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange689Table : List Erdos1011PriceWitness := [
  ⟨689, 1, 8, 6, 42⟩,
  ⟨689, 16, 8, 8, 44⟩,
  ⟨689, 17, 8, 8, 68⟩,
  ⟨689, 32, 8, 6, 44⟩,
  ⟨689, 33, 8, 8, 68⟩,
  ⟨689, 128, 8, 8, 44⟩,
  ⟨689, 129, 8, 8, 68⟩,
  ⟨689, 144, 8, 10, 70⟩,
  ⟨689, 145, 8, 10, 80⟩,
  ⟨689, 160, 8, 8, 70⟩,
  ⟨689, 161, 8, 10, 80⟩,
  ⟨689, 512, 8, 8, 44⟩,
  ⟨689, 513, 8, 8, 68⟩,
  ⟨689, 528, 8, 10, 70⟩,
  ⟨689, 529, 8, 10, 80⟩,
  ⟨689, 544, 8, 8, 70⟩,
  ⟨689, 545, 8, 10, 80⟩,
  ⟨689, 640, 6, 10, 64⟩,
  ⟨689, 641, 6, 10, 74⟩,
  ⟨689, 656, 6, 10, 74⟩,
  ⟨689, 657, 6, 10, 74⟩,
  ⟨689, 672, 6, 10, 74⟩,
  ⟨689, 673, 6, 10, 76⟩,
  ⟨690, 2, 8, 6, 40⟩,
  ⟨690, 16, 8, 8, 40⟩,
  ⟨690, 18, 8, 8, 64⟩,
  ⟨690, 32, 8, 8, 40⟩,
  ⟨690, 34, 8, 8, 64⟩,
  ⟨690, 128, 8, 8, 40⟩,
  ⟨690, 130, 8, 8, 66⟩,
  ⟨690, 144, 8, 8, 68⟩,
  ⟨690, 146, 6, 10, 78⟩,
  ⟨690, 160, 8, 8, 68⟩,
  ⟨690, 162, 6, 10, 78⟩,
  ⟨690, 512, 8, 8, 40⟩,
  ⟨690, 514, 8, 8, 66⟩,
  ⟨690, 528, 8, 8, 68⟩,
  ⟨690, 530, 6, 10, 78⟩,
  ⟨690, 544, 8, 8, 68⟩,
  ⟨690, 546, 6, 10, 78⟩,
  ⟨690, 640, 6, 10, 66⟩,
  ⟨690, 642, 6, 10, 76⟩,
  ⟨690, 656, 6, 10, 76⟩,
  ⟨690, 658, 6, 10, 76⟩,
  ⟨690, 672, 6, 10, 76⟩,
  ⟨690, 674, 6, 10, 76⟩]

theorem erdos1011PriceS10A6L7EdgeRange689Keys : erdos1011PriceS10A6L7EdgeRange689Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange689Domain 689 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange689Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange689Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange689 {R J : Nat}
    (hR : 689 ≤ R ∧ R < 691) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange689Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange689Keys erdos1011PriceS10A6L7EdgeRange689Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange689
