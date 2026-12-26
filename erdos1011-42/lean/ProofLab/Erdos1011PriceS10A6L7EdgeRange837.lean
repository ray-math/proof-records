import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange837Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange837Table : List Erdos1011PriceWitness := [
  ⟨837, 1, 8, 6, 44⟩,
  ⟨837, 4, 8, 6, 42⟩,
  ⟨837, 5, 8, 8, 68⟩,
  ⟨837, 64, 8, 8, 44⟩,
  ⟨837, 68, 8, 8, 68⟩,
  ⟨837, 256, 8, 8, 44⟩,
  ⟨837, 257, 8, 8, 70⟩,
  ⟨837, 260, 8, 8, 68⟩,
  ⟨837, 261, 8, 10, 80⟩,
  ⟨837, 320, 8, 10, 70⟩,
  ⟨837, 324, 8, 10, 80⟩,
  ⟨837, 512, 8, 8, 44⟩,
  ⟨837, 513, 8, 8, 70⟩,
  ⟨837, 516, 8, 8, 68⟩,
  ⟨837, 517, 8, 10, 80⟩,
  ⟨837, 576, 8, 10, 70⟩,
  ⟨837, 580, 8, 10, 80⟩,
  ⟨837, 768, 6, 10, 64⟩,
  ⟨837, 769, 6, 10, 74⟩,
  ⟨837, 772, 6, 10, 74⟩,
  ⟨837, 773, 6, 10, 76⟩,
  ⟨837, 832, 6, 10, 74⟩,
  ⟨837, 836, 6, 10, 74⟩,
  ⟨838, 2, 8, 6, 44⟩,
  ⟨838, 4, 8, 8, 44⟩,
  ⟨838, 64, 8, 6, 42⟩,
  ⟨838, 66, 8, 8, 68⟩,
  ⟨838, 68, 8, 8, 68⟩,
  ⟨838, 256, 8, 8, 44⟩,
  ⟨838, 258, 8, 8, 70⟩,
  ⟨838, 260, 8, 10, 70⟩,
  ⟨838, 320, 8, 8, 68⟩,
  ⟨838, 322, 8, 10, 80⟩,
  ⟨838, 324, 8, 10, 80⟩,
  ⟨838, 512, 8, 8, 44⟩,
  ⟨838, 514, 8, 8, 70⟩,
  ⟨838, 516, 8, 10, 70⟩,
  ⟨838, 576, 8, 8, 68⟩,
  ⟨838, 578, 8, 10, 80⟩,
  ⟨838, 580, 8, 10, 80⟩,
  ⟨838, 768, 6, 10, 64⟩,
  ⟨838, 770, 6, 10, 74⟩,
  ⟨838, 772, 6, 10, 74⟩,
  ⟨838, 832, 6, 10, 74⟩,
  ⟨838, 834, 6, 10, 76⟩,
  ⟨838, 836, 6, 10, 74⟩,
  ⟨839, 1, 6, 6, 44⟩,
  ⟨839, 2, 6, 6, 44⟩,
  ⟨839, 4, 6, 6, 44⟩,
  ⟨839, 5, 6, 8, 70⟩,
  ⟨839, 64, 6, 6, 44⟩,
  ⟨839, 66, 6, 8, 70⟩,
  ⟨839, 68, 6, 6, 70⟩,
  ⟨839, 256, 6, 6, 44⟩,
  ⟨839, 257, 6, 8, 70⟩,
  ⟨839, 258, 6, 8, 70⟩,
  ⟨839, 260, 6, 8, 70⟩,
  ⟨839, 261, 6, 8, 88⟩,
  ⟨839, 320, 6, 8, 70⟩,
  ⟨839, 322, 6, 8, 88⟩,
  ⟨839, 324, 6, 8, 86⟩,
  ⟨839, 512, 6, 6, 44⟩,
  ⟨839, 513, 6, 8, 70⟩,
  ⟨839, 514, 6, 8, 70⟩,
  ⟨839, 516, 6, 8, 70⟩,
  ⟨839, 517, 6, 8, 88⟩,
  ⟨839, 576, 6, 8, 70⟩,
  ⟨839, 578, 6, 8, 88⟩,
  ⟨839, 580, 6, 8, 86⟩,
  ⟨839, 768, 6, 8, 70⟩,
  ⟨839, 769, 4, 10, 88⟩,
  ⟨839, 770, 4, 10, 88⟩,
  ⟨839, 772, 6, 8, 88⟩,
  ⟨839, 773, 4, 10, 94⟩,
  ⟨839, 832, 6, 8, 88⟩,
  ⟨839, 834, 4, 10, 94⟩,
  ⟨839, 836, 6, 10, 94⟩]

theorem erdos1011PriceS10A6L7EdgeRange837Keys : erdos1011PriceS10A6L7EdgeRange837Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange837Domain 837 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange837Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange837Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange837 {R J : Nat}
    (hR : 837 ≤ R ∧ R < 840) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange837Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange837Keys erdos1011PriceS10A6L7EdgeRange837Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange837
