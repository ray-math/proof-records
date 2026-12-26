import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange802Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange802Table : List Erdos1011PriceWitness := [
  ⟨802, 2, 10, 8, 38⟩,
  ⟨802, 32, 10, 8, 38⟩,
  ⟨802, 34, 8, 8, 56⟩,
  ⟨802, 256, 8, 10, 38⟩,
  ⟨802, 258, 8, 10, 56⟩,
  ⟨802, 288, 8, 10, 56⟩,
  ⟨802, 290, 8, 10, 58⟩,
  ⟨802, 512, 8, 10, 38⟩,
  ⟨802, 514, 8, 10, 56⟩,
  ⟨802, 544, 8, 10, 56⟩,
  ⟨802, 546, 8, 10, 58⟩,
  ⟨802, 768, 6, 10, 56⟩,
  ⟨802, 770, 6, 12, 58⟩,
  ⟨802, 800, 6, 12, 58⟩,
  ⟨802, 802, 0, 12, 48⟩,
  ⟨803, 1, 8, 6, 44⟩,
  ⟨803, 2, 8, 8, 44⟩,
  ⟨803, 32, 8, 6, 42⟩,
  ⟨803, 33, 8, 8, 68⟩,
  ⟨803, 34, 8, 8, 68⟩,
  ⟨803, 256, 8, 8, 44⟩,
  ⟨803, 257, 8, 8, 70⟩,
  ⟨803, 258, 8, 10, 70⟩,
  ⟨803, 288, 8, 8, 68⟩,
  ⟨803, 289, 8, 10, 80⟩,
  ⟨803, 290, 8, 10, 80⟩,
  ⟨803, 512, 8, 8, 44⟩,
  ⟨803, 513, 8, 8, 70⟩,
  ⟨803, 514, 8, 10, 70⟩,
  ⟨803, 544, 8, 8, 68⟩,
  ⟨803, 545, 8, 10, 80⟩,
  ⟨803, 546, 8, 10, 80⟩,
  ⟨803, 768, 6, 10, 64⟩,
  ⟨803, 769, 6, 10, 74⟩,
  ⟨803, 770, 6, 10, 74⟩,
  ⟨803, 800, 6, 10, 74⟩,
  ⟨803, 801, 6, 10, 76⟩,
  ⟨803, 802, 6, 10, 74⟩,
  ⟨804, 4, 10, 8, 38⟩,
  ⟨804, 32, 10, 8, 38⟩,
  ⟨804, 36, 8, 8, 56⟩,
  ⟨804, 256, 8, 10, 38⟩,
  ⟨804, 260, 8, 10, 56⟩,
  ⟨804, 288, 8, 10, 56⟩,
  ⟨804, 292, 8, 10, 58⟩,
  ⟨804, 512, 8, 10, 38⟩,
  ⟨804, 516, 8, 10, 56⟩,
  ⟨804, 544, 8, 10, 56⟩,
  ⟨804, 548, 8, 10, 58⟩,
  ⟨804, 768, 6, 10, 56⟩,
  ⟨804, 772, 6, 12, 58⟩,
  ⟨804, 800, 6, 12, 58⟩,
  ⟨804, 804, 0, 12, 48⟩]

theorem erdos1011PriceS10A6L7EdgeRange802Keys : erdos1011PriceS10A6L7EdgeRange802Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange802Domain 802 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange802Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange802Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange802 {R J : Nat}
    (hR : 802 ≤ R ∧ R < 805) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange802Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange802Keys erdos1011PriceS10A6L7EdgeRange802Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange802
