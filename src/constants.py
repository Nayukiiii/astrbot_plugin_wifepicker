# src/constants.py
from ..keyword_trigger import KeywordRoute, PermissionLevel

_DEFAULT_KEYWORD_ROUTES: tuple[KeywordRoute, ...] = (
    KeywordRoute(keyword="今日老婆", action="draw_wife"),
    # 「抽老婆」交给 animewifex（二次元老婆 + 自动联动群友），避免两插件重复响应。
    # wifepicker 的群友单抽走「今日老婆」。
    KeywordRoute(keyword="我的老婆", action="show_history"),
    KeywordRoute(keyword="抽取历史", action="show_history"),
    KeywordRoute(keyword="强娶", action="force_marry"),
    KeywordRoute(keyword="关系图", action="show_graph"),
    KeywordRoute(keyword="羁绊图谱", action="show_graph"),
    KeywordRoute(keyword="rbq排行", action="rbq_ranking"),
    KeywordRoute(keyword="今日玩法", action="today_status"),
    KeywordRoute(keyword="老婆状态", action="today_status"),
    KeywordRoute(keyword="老婆日报", action="today_status"),
    KeywordRoute(keyword="抽老婆帮助", action="show_help"),
    KeywordRoute(keyword="老婆插件帮助", action="show_help"),
    KeywordRoute(keyword="日群友", action="ri"),
    KeywordRoute(keyword="我也日", action="wo_ye_ri"),
    KeywordRoute(keyword="日群友排行", action="ri_ranking"),
    KeywordRoute(keyword="日群友关系图", action="ri_graph"),
    KeywordRoute(keyword="好感度排行", action="affinity_ranking"),
    KeywordRoute(keyword="好感度", action="affinity_query"),
    KeywordRoute(keyword="恩爱排行", action="love_ranking"),
    KeywordRoute(keyword="二次元CG", action="anime_cg"),
    KeywordRoute(keyword="次元CG", action="anime_cg"),
    KeywordRoute(
        keyword="重置记录",
        action="reset_records",
        permission=PermissionLevel.ADMIN,
    ),
    KeywordRoute(
        keyword="重置强娶时间",
        action="reset_force_cd",
        permission=PermissionLevel.ADMIN,
    ),
)
