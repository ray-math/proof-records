import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange736Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange736Table : List Erdos1011PriceWitness := [
  ⟨736, 32, 8, 8, 36⟩,
  ⟨736, 64, 8, 8, 36⟩,
  ⟨736, 128, 8, 8, 36⟩,
  ⟨736, 160, 8, 10, 54⟩,
  ⟨736, 192, 8, 10, 54⟩,
  ⟨736, 512, 8, 8, 36⟩,
  ⟨736, 544, 8, 10, 54⟩,
  ⟨736, 576, 8, 10, 54⟩,
  ⟨736, 640, 8, 10, 54⟩,
  ⟨736, 672, 6, 12, 60⟩,
  ⟨736, 704, 6, 12, 60⟩,
  ⟨737, 1, 8, 6, 40⟩,
  ⟨737, 32, 8, 6, 40⟩,
  ⟨737, 33, 8, 8, 64⟩,
  ⟨737, 64, 8, 8, 40⟩,
  ⟨737, 128, 8, 8, 40⟩,
  ⟨737, 129, 8, 8, 66⟩,
  ⟨737, 160, 8, 8, 66⟩,
  ⟨737, 161, 6, 10, 78⟩,
  ⟨737, 192, 6, 10, 66⟩,
  ⟨737, 512, 8, 8, 40⟩,
  ⟨737, 513, 8, 8, 66⟩,
  ⟨737, 544, 8, 8, 66⟩,
  ⟨737, 545, 6, 10, 78⟩,
  ⟨737, 576, 6, 10, 66⟩,
  ⟨737, 640, 6, 10, 66⟩,
  ⟨737, 641, 6, 10, 76⟩,
  ⟨737, 672, 6, 10, 76⟩,
  ⟨737, 673, 6, 10, 78⟩,
  ⟨737, 704, 6, 10, 76⟩,
  ⟨738, 2, 8, 6, 42⟩,
  ⟨738, 32, 8, 8, 44⟩,
  ⟨738, 34, 8, 8, 68⟩,
  ⟨738, 64, 8, 6, 44⟩,
  ⟨738, 66, 8, 8, 68⟩,
  ⟨738, 128, 8, 8, 44⟩,
  ⟨738, 130, 8, 8, 68⟩,
  ⟨738, 160, 8, 10, 70⟩,
  ⟨738, 162, 8, 10, 80⟩,
  ⟨738, 192, 8, 8, 70⟩,
  ⟨738, 194, 8, 10, 80⟩,
  ⟨738, 512, 8, 8, 44⟩,
  ⟨738, 514, 8, 8, 68⟩,
  ⟨738, 544, 8, 10, 70⟩,
  ⟨738, 546, 8, 10, 80⟩,
  ⟨738, 576, 8, 8, 70⟩,
  ⟨738, 578, 8, 10, 80⟩,
  ⟨738, 640, 6, 10, 64⟩,
  ⟨738, 642, 6, 10, 74⟩,
  ⟨738, 672, 6, 10, 74⟩,
  ⟨738, 674, 6, 10, 74⟩,
  ⟨738, 704, 6, 10, 74⟩,
  ⟨738, 706, 6, 10, 76⟩]

theorem erdos1011PriceS10A6L7EdgeRange736Keys : erdos1011PriceS10A6L7EdgeRange736Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange736Domain 736 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange736Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange736Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange736 {R J : Nat}
    (hR : 736 ≤ R ∧ R < 739) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange736Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange736Keys erdos1011PriceS10A6L7EdgeRange736Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange736
