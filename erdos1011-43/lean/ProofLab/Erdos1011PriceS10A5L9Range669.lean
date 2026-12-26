import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range669Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range669Table : List Erdos1011PriceWitness := [
  ⟨669, 1, 6, 4, 44⟩,
  ⟨669, 4, 6, 6, 46⟩,
  ⟨669, 5, 6, 6, 70⟩,
  ⟨669, 8, 6, 8, 44⟩,
  ⟨669, 9, 6, 6, 70⟩,
  ⟨669, 16, 6, 6, 46⟩,
  ⟨669, 17, 6, 6, 70⟩,
  ⟨669, 20, 6, 6, 72⟩,
  ⟨669, 21, 6, 6, 86⟩,
  ⟨669, 128, 6, 4, 46⟩,
  ⟨669, 129, 6, 4, 70⟩,
  ⟨669, 132, 6, 6, 70⟩,
  ⟨669, 133, 6, 6, 84⟩,
  ⟨669, 136, 6, 8, 70⟩,
  ⟨669, 137, 6, 8, 84⟩,
  ⟨669, 144, 6, 6, 70⟩,
  ⟨669, 145, 6, 6, 82⟩,
  ⟨669, 148, 6, 6, 84⟩,
  ⟨669, 149, 6, 8, 88⟩,
  ⟨669, 512, 6, 8, 44⟩,
  ⟨669, 513, 6, 6, 70⟩,
  ⟨669, 516, 6, 8, 70⟩,
  ⟨669, 517, 6, 8, 84⟩,
  ⟨669, 520, 4, 8, 68⟩,
  ⟨669, 521, 4, 8, 80⟩,
  ⟨669, 528, 6, 8, 70⟩,
  ⟨669, 529, 6, 8, 84⟩,
  ⟨669, 532, 4, 8, 84⟩,
  ⟨669, 533, 4, 8, 90⟩,
  ⟨669, 640, 6, 8, 70⟩,
  ⟨669, 641, 6, 8, 84⟩,
  ⟨669, 644, 6, 8, 84⟩,
  ⟨669, 645, 6, 8, 88⟩,
  ⟨669, 648, 4, 8, 80⟩,
  ⟨669, 649, 4, 8, 86⟩,
  ⟨669, 656, 4, 8, 84⟩,
  ⟨669, 657, 6, 8, 86⟩,
  ⟨669, 660, 4, 8, 86⟩,
  ⟨669, 661, 6, 8, 84⟩,
  ⟨670, 2, 6, 6, 36⟩,
  ⟨670, 4, 6, 6, 36⟩,
  ⟨670, 8, 6, 6, 36⟩,
  ⟨670, 10, 6, 6, 64⟩,
  ⟨670, 16, 6, 6, 36⟩,
  ⟨670, 18, 6, 6, 62⟩,
  ⟨670, 20, 6, 6, 64⟩,
  ⟨670, 128, 6, 4, 36⟩,
  ⟨670, 130, 6, 6, 60⟩,
  ⟨670, 132, 6, 6, 62⟩,
  ⟨670, 136, 6, 6, 62⟩,
  ⟨670, 138, 6, 8, 78⟩,
  ⟨670, 144, 6, 6, 60⟩,
  ⟨670, 146, 6, 6, 74⟩,
  ⟨670, 148, 6, 8, 78⟩,
  ⟨670, 512, 6, 6, 36⟩,
  ⟨670, 514, 6, 6, 64⟩,
  ⟨670, 516, 6, 8, 64⟩,
  ⟨670, 520, 6, 8, 64⟩,
  ⟨670, 522, 4, 8, 78⟩,
  ⟨670, 528, 6, 6, 64⟩,
  ⟨670, 530, 4, 8, 80⟩,
  ⟨670, 532, 4, 8, 78⟩,
  ⟨670, 640, 6, 6, 62⟩,
  ⟨670, 642, 6, 8, 78⟩,
  ⟨670, 644, 4, 8, 78⟩,
  ⟨670, 648, 4, 8, 78⟩,
  ⟨670, 650, 4, 8, 84⟩,
  ⟨670, 656, 6, 8, 78⟩,
  ⟨670, 658, 4, 8, 82⟩,
  ⟨670, 660, 4, 8, 84⟩]

theorem erdos1011PriceS10A5L9Range669Keys : erdos1011PriceS10A5L9Range669Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range669Domain 669 2 := by decide +kernel

theorem erdos1011PriceS10A5L9Range669Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range669Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range669 {R J : Nat}
    (hR : 669 ≤ R ∧ R < 671) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range669Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range669Keys erdos1011PriceS10A5L9Range669Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range669
